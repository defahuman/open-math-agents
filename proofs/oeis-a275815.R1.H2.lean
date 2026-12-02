import OMAReductions.R_oeis_a275815_R1

namespace A275815Work

open OMA.S_oeis_a275815

def lineMoves (ℓ : ℕ) (f : Fin ℓ → Bool) : ℕ :=
  ∑ i : Fin ℓ,
    if f i then 0
    else (if ∃ j : Fin ℓ, j < i ∧ f j = true then 1 else 0) +
         (if ∃ j : Fin ℓ, i < j ∧ f j = true then 1 else 0)

def lineE (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (f : Fin ℓ → Bool) : ℕ :=
  (if f ⟨0, by omega⟩ then 0 else 1) + (if f ⟨ℓ - 1, by omega⟩ then 0 else 1)

def lineS (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (f : Fin ℓ → Bool) : ℕ :=
  (if f ⟨0, by omega⟩ = f ⟨1, by omega⟩ then 1 else 0) +
  (if f ⟨ℓ - 1, by omega⟩ = f ⟨ℓ - 2, by omega⟩ then 1 else 0)

lemma lineMoves_empty (ℓ : ℕ) (f : Fin ℓ → Bool) (hf : ∀ i, f i = false) :
    lineMoves ℓ f = 0 := by
  unfold lineMoves
  apply Finset.sum_eq_zero
  intro i _
  simp [hf]

lemma card_filter_gt (ℓ : ℕ) (a : Fin ℓ) :
    (Finset.univ.filter (fun i : Fin ℓ => a < i)).card = ℓ - 1 - a.val := by
  have hℓ : 0 < ℓ := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
  have h1 : Finset.univ.filter (fun i : Fin ℓ => a < i) =
      (Finset.Ioc a ⟨ℓ - 1, by omega⟩) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioc]
    constructor
    · intro h; exact ⟨h, by change i.val ≤ ℓ - 1; omega⟩
    · intro h; exact h.1
  rw [h1, Fin.card_Ioc]

lemma card_filter_lt (ℓ : ℕ) (b : Fin ℓ) :
    (Finset.univ.filter (fun i : Fin ℓ => i < b)).card = b.val := by
  have h1 : Finset.univ.filter (fun i : Fin ℓ => i < b) = Finset.Iio b := by
    ext i; simp
  rw [h1, Fin.card_Iio]

lemma lineMoves_eq_nonempty (ℓ : ℕ) (f : Fin ℓ → Bool)
    (hne : (Finset.univ.filter (fun i : Fin ℓ => f i = true)).Nonempty) :
    let S := Finset.univ.filter (fun i : Fin ℓ => f i = true)
    let a := S.min' hne
    let b := S.max' hne
    lineMoves ℓ f + 2 * (S.card - 1) + a.val + (ℓ - 1 - b.val) = 2 * (ℓ - 1) := by
  intro S a b
  have ha_mem : a ∈ S := Finset.min'_mem S hne
  have hb_mem : b ∈ S := Finset.max'_mem S hne
  have ha_le : ∀ x ∈ S, a ≤ x := fun x hx => Finset.min'_le S x hx
  have hle_b : ∀ x ∈ S, x ≤ b := fun x hx => Finset.le_max' S x hx
  have hL : ∀ i : Fin ℓ, (∃ j : Fin ℓ, j < i ∧ f j = true) ↔ a < i := by
    intro i
    constructor
    · rintro ⟨j, hji, hfj⟩
      have hj : j ∈ S := by simp [S, hfj]
      exact lt_of_le_of_lt (ha_le j hj) hji
    · intro hai
      exact ⟨a, hai, (Finset.mem_filter.mp ha_mem).2⟩
  have hR : ∀ i : Fin ℓ, (∃ j : Fin ℓ, i < j ∧ f j = true) ↔ i < b := by
    intro i
    constructor
    · rintro ⟨j, hij, hfj⟩
      have hj : j ∈ S := by simp [S, hfj]
      exact lt_of_lt_of_le hij (hle_b j hj)
    · intro hib
      exact ⟨b, hib, (Finset.mem_filter.mp hb_mem).2⟩
  have hsum : lineMoves ℓ f =
      ((Finset.univ.filter (fun i : Fin ℓ => a < i)) \ S).card +
      ((Finset.univ.filter (fun i : Fin ℓ => i < b)) \ S).card := by
    unfold lineMoves
    simp_rw [hL, hR]
    have hsplit : ∀ i : Fin ℓ,
        (if f i = true then 0 else (if a < i then 1 else 0) + (if i < b then 1 else 0)) =
        (if a < i ∧ f i ≠ true then 1 else 0) + (if i < b ∧ f i ≠ true then 1 else 0) := by
      intro i; cases f i <;> simp
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]
    congr 1
    · congr 1; ext i; simp [S]
    · congr 1; ext i; simp [S]
  have hsubA : S.erase a ⊆ Finset.univ.filter (fun i : Fin ℓ => a < i) := by
    intro x hx
    rw [Finset.mem_erase] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact lt_of_le_of_ne (ha_le x hx.2) (Ne.symm hx.1)
  have hsubB : S.erase b ⊆ Finset.univ.filter (fun i : Fin ℓ => i < b) := by
    intro x hx
    rw [Finset.mem_erase] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact lt_of_le_of_ne (hle_b x hx.2) hx.1
  have hdiffA : (Finset.univ.filter (fun i : Fin ℓ => a < i)) \ S =
      (Finset.univ.filter (fun i : Fin ℓ => a < i)) \ S.erase a := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨hax, hxS⟩; exact ⟨hax, fun h => hxS h.2⟩
    · rintro ⟨hax, hxE⟩; exact ⟨hax, fun hxS => hxE ⟨ne_of_gt hax, hxS⟩⟩
  have hdiffB : (Finset.univ.filter (fun i : Fin ℓ => i < b)) \ S =
      (Finset.univ.filter (fun i : Fin ℓ => i < b)) \ S.erase b := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨hxb, hxS⟩; exact ⟨hxb, fun h => hxS h.2⟩
    · rintro ⟨hxb, hxE⟩; exact ⟨hxb, fun hxS => hxE ⟨ne_of_lt hxb, hxS⟩⟩
  rw [hsum, hdiffA, hdiffB, Finset.card_sdiff_of_subset hsubA, Finset.card_sdiff_of_subset hsubB,
      card_filter_gt, card_filter_lt, Finset.card_erase_of_mem ha_mem,
      Finset.card_erase_of_mem hb_mem]
  have h1 : S.card - 1 ≤ ℓ - 1 - a.val := by
    have := Finset.card_le_card hsubA
    rw [Finset.card_erase_of_mem ha_mem, card_filter_gt] at this
    exact this
  have h2 : S.card - 1 ≤ b.val := by
    have := Finset.card_le_card hsubB
    rw [Finset.card_erase_of_mem hb_mem, card_filter_lt] at this
    exact this
  have ha_lt : a.val < ℓ := a.isLt
  have hb_lt : b.val < ℓ := b.isLt
  omega

lemma lineMoves_le_base (ℓ : ℕ) (hℓ : 3 ≤ ℓ) (f : Fin ℓ → Bool) :
    lineMoves ℓ f ≤ 2 * (ℓ - 2) := by
  by_cases hne : (Finset.univ.filter (fun i : Fin ℓ => f i = true)).Nonempty
  · set S := Finset.univ.filter (fun i : Fin ℓ => f i = true)
    have h := lineMoves_eq_nonempty ℓ f hne
    dsimp only at h
    set a := S.min' hne
    set b := S.max' hne
    change lineMoves ℓ f + 2 * (S.card - 1) + a.val + (ℓ - 1 - b.val) = 2 * (ℓ - 1) at h
    have hcard : 1 ≤ S.card := Finset.one_le_card.mpr hne
    by_cases h1 : S.card = 1
    · have hab : a = b := by
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
        have ha : a ∈ S := Finset.min'_mem S hne
        have hb : b ∈ S := Finset.max'_mem S hne
        rw [hx, Finset.mem_singleton] at ha hb
        exact ha.trans hb.symm
      rw [hab] at h
      have hb_lt : b.val < ℓ := b.isLt
      omega
    · omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hf : ∀ i, f i = false := by
      intro i
      by_contra h
      have hi : i ∈ Finset.univ.filter (fun i : Fin ℓ => f i = true) := by
        simp [Bool.eq_true_of_not_eq_false h]
      rw [hne] at hi
      exact Finset.notMem_empty i hi
    rw [lineMoves_empty ℓ f hf]
    omega

lemma lineMoves_le_four (f : Fin 4 → Bool) :
    2 * lineMoves 4 f + lineE 4 (by omega) f ≤ 8 := by
  decide +revert

lemma lineMoves_le_five (ℓ : ℕ) (hℓ : 5 ≤ ℓ) (f : Fin ℓ → Bool) :
    lineMoves ℓ f + lineE ℓ (by omega) f ≤ 2 * (ℓ - 2) := by
  unfold lineE
  by_cases hne : (Finset.univ.filter (fun i : Fin ℓ => f i = true)).Nonempty
  · set S := Finset.univ.filter (fun i : Fin ℓ => f i = true)
    have h := lineMoves_eq_nonempty ℓ f hne
    dsimp only at h
    set a := S.min' hne
    set b := S.max' hne
    change lineMoves ℓ f + 2 * (S.card - 1) + a.val + (ℓ - 1 - b.val) = 2 * (ℓ - 1) at h
    have ha_mem : a ∈ S := Finset.min'_mem S hne
    have hb_mem : b ∈ S := Finset.max'_mem S hne
    have hcard : 1 ≤ S.card := Finset.one_le_card.mpr hne
    by_cases h1 : S.card = 1
    · have hab : a = b := by
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
        rw [hx, Finset.mem_singleton] at ha_mem hb_mem
        exact ha_mem.trans hb_mem.symm
      rw [hab] at h
      have hb_lt : b.val < ℓ := b.isLt
      split_ifs <;> omega
    · have hb_islt : b.val < ℓ := b.isLt
      have ha_pos : f ⟨0, by omega⟩ = false → 1 ≤ a.val := by
        intro hf0
        have ha_ne : a ≠ ⟨0, by omega⟩ := by
          intro heq
          have := (Finset.mem_filter.mp ha_mem).2
          rw [heq, hf0] at this; contradiction
        exact Nat.pos_of_ne_zero (fun hz => ha_ne (Fin.ext hz))
      have hb_lt : f ⟨ℓ - 1, by omega⟩ = false → b.val ≤ ℓ - 2 := by
        intro hfl
        have hb_ne : b ≠ ⟨ℓ - 1, by omega⟩ := by
          intro heq
          have := (Finset.mem_filter.mp hb_mem).2
          rw [heq, hfl] at this; contradiction
        have hne' : b.val ≠ ℓ - 1 := fun hz => hb_ne (Fin.ext hz)
        omega
      cases h0 : f ⟨0, by omega⟩ <;> cases hl : f ⟨ℓ - 1, by omega⟩ <;>
      simp only [Bool.false_eq_true, ↓reduceIte]
      · have := ha_pos h0; have := hb_lt hl; omega
      · have := ha_pos h0; omega
      · have := hb_lt hl; omega
      · omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hf : ∀ i, f i = false := by
      intro i
      by_contra h
      have hi : i ∈ Finset.univ.filter (fun i : Fin ℓ => f i = true) := by
        simp [Bool.eq_true_of_not_eq_false h]
      rw [hne] at hi
      exact Finset.notMem_empty i hi
    rw [lineMoves_empty ℓ f hf]
    split_ifs <;> omega

lemma lineMoves_le_seven (ℓ : ℕ) (hℓ : 7 ≤ ℓ) (f : Fin ℓ → Bool) :
    lineMoves ℓ f + lineE ℓ (by omega) f + lineS ℓ (by omega) f ≤ 2 * (ℓ - 2) := by
  unfold lineE lineS
  by_cases hne : (Finset.univ.filter (fun i : Fin ℓ => f i = true)).Nonempty
  · set S := Finset.univ.filter (fun i : Fin ℓ => f i = true)
    have h := lineMoves_eq_nonempty ℓ f hne
    dsimp only at h
    set a := S.min' hne
    set b := S.max' hne
    change lineMoves ℓ f + 2 * (S.card - 1) + a.val + (ℓ - 1 - b.val) = 2 * (ℓ - 1) at h
    have ha_mem : a ∈ S := Finset.min'_mem S hne
    have hb_mem : b ∈ S := Finset.max'_mem S hne
    have hcard : 1 ≤ S.card := Finset.one_le_card.mpr hne
    by_cases h1 : S.card = 1
    · have hab : a = b := by
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
        rw [hx, Finset.mem_singleton] at ha_mem hb_mem
        exact ha_mem.trans hb_mem.symm
      rw [hab] at h
      have hb_lt : b.val < ℓ := b.isLt
      split_ifs <;> omega
    · -- S.card ≥ 2
      have hb_islt : b.val < ℓ := b.isLt
      have ha_ne0 : f ⟨0, by omega⟩ = false → 1 ≤ a.val := by
        intro hf0
        have : a ≠ ⟨0, by omega⟩ := by
          intro heq; have := (Finset.mem_filter.mp ha_mem).2; rw [heq, hf0] at this; contradiction
        exact Nat.pos_of_ne_zero (fun hz => this (Fin.ext hz))
      have ha_ne1 : f ⟨0, by omega⟩ = false → f ⟨1, by omega⟩ = false → 2 ≤ a.val := by
        intro hf0 hf1
        have h0 := ha_ne0 hf0
        have : a ≠ ⟨1, by omega⟩ := by
          intro heq; have := (Finset.mem_filter.mp ha_mem).2; rw [heq, hf1] at this; contradiction
        have : a.val ≠ 1 := fun hz => this (Fin.ext hz)
        omega
      have hb_ne1 : f ⟨ℓ - 1, by omega⟩ = false → b.val ≤ ℓ - 2 := by
        intro hfl
        have hb_ne : b ≠ ⟨ℓ - 1, by omega⟩ := by
          intro heq; have := (Finset.mem_filter.mp hb_mem).2; rw [heq, hfl] at this; contradiction
        have hne' : b.val ≠ ℓ - 1 := fun hz => hb_ne (Fin.ext hz)
        omega
      have hb_ne2 : f ⟨ℓ - 1, by omega⟩ = false → f ⟨ℓ - 2, by omega⟩ = false → b.val ≤ ℓ - 3 := by
        intro hfl hfl2
        have h1' := hb_ne1 hfl
        have : b ≠ ⟨ℓ - 2, by omega⟩ := by
          intro heq; have := (Finset.mem_filter.mp hb_mem).2; rw [heq, hfl2] at this; contradiction
        have : b.val ≠ ℓ - 2 := fun hz => this (Fin.ext hz)
        omega
      have hcard4 : f ⟨0, by omega⟩ = true → f ⟨1, by omega⟩ = true →
          f ⟨ℓ - 1, by omega⟩ = true → f ⟨ℓ - 2, by omega⟩ = true → 4 ≤ S.card := by
        intro h0 h1' hl hl2
        have hsub : ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨ℓ - 2, by omega⟩, ⟨ℓ - 1, by omega⟩} : Finset (Fin ℓ)) ⊆ S := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> simp [S, h0, h1', hl, hl2]
        have h4 : ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨ℓ - 2, by omega⟩, ⟨ℓ - 1, by omega⟩} : Finset (Fin ℓ)).card = 4 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
              Finset.card_insert_of_notMem, Finset.card_singleton] <;>
          simp [Fin.ext_iff] <;> omega
        linarith [Finset.card_le_card hsub]
      have hL_both : f ⟨0, by omega⟩ = true → f ⟨1, by omega⟩ = true →
          3 ≤ S.card ∨ b.val ≤ 1 := by
        intro h0 h1'
        by_cases h3 : 3 ≤ S.card
        · exact Or.inl h3
        · right
          have hsub : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin ℓ)) ⊆ S := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> simp [S, h0, h1']
          have h2 : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin ℓ)).card = 2 := by
            rw [Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp [Fin.ext_iff]
          have heq : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin ℓ)) = S :=
            Finset.eq_of_subset_of_card_le hsub (by omega)
          rw [← heq] at hb_mem
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb_mem
          rcases hb_mem with hb' | hb' <;> rw [hb'] <;> simp
      have hR_both : f ⟨ℓ - 1, by omega⟩ = true → f ⟨ℓ - 2, by omega⟩ = true →
          3 ≤ S.card ∨ ℓ - 2 ≤ a.val := by
        intro hl hl2
        by_cases h3 : 3 ≤ S.card
        · exact Or.inl h3
        · right
          have hsub : ({⟨ℓ - 2, by omega⟩, ⟨ℓ - 1, by omega⟩} : Finset (Fin ℓ)) ⊆ S := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> simp [S, hl, hl2]
          have h2 : ({⟨ℓ - 2, by omega⟩, ⟨ℓ - 1, by omega⟩} : Finset (Fin ℓ)).card = 2 := by
            rw [Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp [Fin.ext_iff] <;> omega
          have heq : ({⟨ℓ - 2, by omega⟩, ⟨ℓ - 1, by omega⟩} : Finset (Fin ℓ)) = S :=
            Finset.eq_of_subset_of_card_le hsub (by omega)
          rw [← heq] at ha_mem
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem
          rcases ha_mem with ha' | ha' <;> rw [ha'] <;> simp <;> omega
      cases h0 : f ⟨0, by omega⟩ <;> cases h1' : f ⟨1, by omega⟩ <;>
      cases hl : f ⟨ℓ - 1, by omega⟩ <;> cases hl2 : f ⟨ℓ - 2, by omega⟩ <;>
      simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
      all_goals
        try (have := ha_ne0 h0)
        try (have := ha_ne1 h0 h1')
        try (have := hb_ne1 hl)
        try (have := hb_ne2 hl hl2)
        try (have := hcard4 h0 h1' hl hl2)
        try (have := hL_both h0 h1')
        try (have := hR_both hl hl2)
        omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hf : ∀ i, f i = false := by
      intro i
      by_contra h
      have hi : i ∈ Finset.univ.filter (fun i : Fin ℓ => f i = true) := by
        simp [Bool.eq_true_of_not_eq_false h]
      rw [hne] at hi
      exact Finset.notMem_empty i hi
    rw [lineMoves_empty ℓ f hf]
    split_ifs <;> omega

def diagWeight (ℓ : ℕ) : ℕ :=
  if 5 ≤ ℓ then 2 else if ℓ = 4 then 1 else 0

lemma lineMoves_le_weighted (ℓ : ℕ) (hℓ : 3 ≤ ℓ) (f : Fin ℓ → Bool) :
    2 * lineMoves ℓ f + diagWeight ℓ * lineE ℓ (by omega) f ≤ 4 * (ℓ - 2) := by
  unfold diagWeight
  split_ifs with h5 h4
  · have := lineMoves_le_five ℓ h5 f; omega
  · subst h4; have := lineMoves_le_four f; omega
  · have := lineMoves_le_base ℓ hℓ f; omega

lemma diagWeight_pair_ge_two (n j : ℕ) (hn : 7 ≤ n) (hj1 : 1 ≤ j) (hj2 : j ≤ n - 2) :
    2 ≤ diagWeight (j + 1) + diagWeight (n - j) := by
  unfold diagWeight
  split_ifs <;> omega

lemma lineMoves_len1 (ℓ : ℕ) (h : ℓ = 1) (f : Fin ℓ → Bool) : lineMoves ℓ f = 0 := by
  subst h; decide +revert

lemma lineMoves_len2 (ℓ : ℕ) (h : ℓ = 2) (f : Fin ℓ → Bool) :
    lineMoves ℓ f = if f ⟨0, by omega⟩ ≠ f ⟨1, by omega⟩ then 1 else 0 := by
  subst h; decide +revert

lemma lineMoves_border_le (n : ℕ) (hn : 4 ≤ n) (f : Fin n → Bool) :
    lineMoves n f ≤
      (if f ⟨0, by omega⟩ then 0 else 1) +
      (if f ⟨1, by omega⟩ then 0 else if f ⟨0, by omega⟩ then 2 else 1) +
      (∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i => 2 ≤ i.val ∧ i.val ≤ n - 3),
        if f i then 0 else 2) +
      (if f ⟨n - 2, by omega⟩ then 0 else if f ⟨n - 1, by omega⟩ then 2 else 1) +
      (if f ⟨n - 1, by omega⟩ then 0 else 1) := by
  unfold lineMoves
  set g : Fin n → ℕ := fun i =>
    if f i then 0
    else (if ∃ j : Fin n, j < i ∧ f j = true then 1 else 0) +
         (if ∃ j : Fin n, i < j ∧ f j = true then 1 else 0)
  have hpart : (Finset.univ : Finset (Fin n)) =
      {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩} ∪
      (Finset.univ : Finset (Fin n)).filter (fun i => 2 ≤ i.val ∧ i.val ≤ n - 3) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_filter, true_and, true_iff, Fin.ext_iff]
    have := i.isLt
    omega
  have hdisj : Disjoint
      ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩} : Finset (Fin n))
      ((Finset.univ : Finset (Fin n)).filter (fun i => 2 ≤ i.val ∧ i.val ≤ n - 3)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx2
    rcases hx1 with rfl | rfl | rfl | rfl <;> simp at hx2 <;> omega
  change ∑ i : Fin n, g i ≤ _
  conv_lhs => rw [hpart]
  rw [Finset.sum_union hdisj]
  rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · have h0 : g ⟨0, by omega⟩ ≤ if f ⟨0, by omega⟩ then 0 else 1 := by
      dsimp only [g]
      have hno : ¬∃ j : Fin n, j < ⟨0, by omega⟩ ∧ f j = true := by
        rintro ⟨j, hj, _⟩; exact Nat.not_lt_zero j.val hj
      cases f ⟨0, by omega⟩ <;> simp [hno] <;> split_ifs <;> omega
    have h1 : g ⟨1, by omega⟩ ≤ if f ⟨1, by omega⟩ then 0 else if f ⟨0, by omega⟩ then 2 else 1 := by
      dsimp only [g]
      cases hf1 : f ⟨1, by omega⟩
      · cases hf0 : f ⟨0, by omega⟩
        · have hno : ¬∃ j : Fin n, j < ⟨1, by omega⟩ ∧ f j = true := by
            rintro ⟨j, hj, hfj⟩
            have hj0 : j = ⟨0, by omega⟩ := Fin.ext (by change j.val < 1 at hj; dsimp only; omega)
            rw [hj0, hf0] at hfj; contradiction
          simp [hno]; split_ifs <;> omega
        · simp; split_ifs <;> omega
      · simp
    have hn2 : g ⟨n - 2, by omega⟩ ≤
        if f ⟨n - 2, by omega⟩ then 0 else if f ⟨n - 1, by omega⟩ then 2 else 1 := by
      dsimp only [g]
      cases hfn2 : f ⟨n - 2, by omega⟩
      · cases hfn1 : f ⟨n - 1, by omega⟩
        · have hno : ¬∃ j : Fin n, ⟨n - 2, by omega⟩ < j ∧ f j = true := by
            rintro ⟨j, hj, hfj⟩
            have hj1 : j = ⟨n - 1, by omega⟩ := Fin.ext (by change n - 2 < j.val at hj; have := j.isLt; dsimp only; omega)
            rw [hj1, hfn1] at hfj; contradiction
          simp [hno]; split_ifs <;> omega
        · simp; split_ifs <;> omega
      · simp
    have hn1 : g ⟨n - 1, by omega⟩ ≤ if f ⟨n - 1, by omega⟩ then 0 else 1 := by
      dsimp only [g]
      have hno : ¬∃ j : Fin n, ⟨n - 1, by omega⟩ < j ∧ f j = true := by
        rintro ⟨j, hj, _⟩; change n - 1 < j.val at hj; have := j.isLt; omega
      cases f ⟨n - 1, by omega⟩ <;> simp [hno] <;> split_ifs <;> omega
    have hmid : ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i => 2 ≤ i.val ∧ i.val ≤ n - 3), g i ≤
        ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i => 2 ≤ i.val ∧ i.val ≤ n - 3),
          (if f i then 0 else 2) := by
      apply Finset.sum_le_sum
      intro i _
      dsimp only [g]
      cases f i <;> simp <;> split_ifs <;> omega
    omega
  · simp [Fin.ext_iff]; omega
  · simp [Fin.ext_iff]; omega
  · simp [Fin.ext_iff]; omega

lemma corner_bound (c a b d : Bool) :
    (if c then 0 else 1) + (if c then 0 else 1) +
    (if a then 0 else if c then 2 else 1) +
    (if b then 0 else if c then 2 else 1) +
    (if a ≠ b then 1 else 0) ≤
    (if c then 0 else 1) + 2 * (if a then 0 else 1) + 2 * (if b then 0 else 1) +
    (if c = d then 1 else 0) + (if a = d then 1 else 0) + (if b = d then 1 else 0) := by
  cases c <;> cases a <;> cases b <;> cases d <;> decide



noncomputable def occ {n : ℕ} (s : Finset (Square n)) (p : Square n) : Bool := by
  classical exact decide (p ∈ s)

noncomputable def rowMoves {n : ℕ} (s : Finset (Square n)) : ℕ := by
  classical
  exact ∑ p : Square n,
    ((if canArrive s p (0, -1) then 1 else 0) + (if canArrive s p (0, 1) then 1 else 0))

noncomputable def colMoves {n : ℕ} (s : Finset (Square n)) : ℕ := by
  classical
  exact ∑ p : Square n,
    ((if canArrive s p (-1, 0) then 1 else 0) + (if canArrive s p (1, 0) then 1 else 0))

noncomputable def mainMoves {n : ℕ} (s : Finset (Square n)) : ℕ := by
  classical
  exact ∑ p : Square n,
    ((if canArrive s p (-1, -1) then 1 else 0) + (if canArrive s p (1, 1) then 1 else 0))

noncomputable def antiMoves {n : ℕ} (s : Finset (Square n)) : ℕ := by
  classical
  exact ∑ p : Square n,
    ((if canArrive s p (-1, 1) then 1 else 0) + (if canArrive s p (1, -1) then 1 else 0))

lemma moves_eq_four_dirs {n : ℕ} (s : Finset (Square n)) :
    moves s = rowMoves s + colMoves s + mainMoves s + antiMoves s := by
  classical
  unfold moves rowMoves colMoves mainMoves antiMoves
  simp_rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  unfold rays
  simp only [Finset.card_filter, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
    Finset.sum_singleton, Prod.mk.injEq, Int.reduceNeg, Int.reduceEq, and_self, or_self,
    not_false_eq_true, and_false, false_and]
  omega

lemma rowMoves_eq_sum {n : ℕ} (s : Finset (Square n)) :
    rowMoves s = ∑ r : Fin n, lineMoves n (fun c => occ s (r, c)) := by
  classical
  unfold rowMoves lineMoves occ
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro c _
  by_cases hmem : (r, c) ∈ s
  · simp [hmem, canArrive]
  · simp only [hmem, decide_false, Bool.false_eq_true, ↓reduceIte]
    congr 1
    · congr 1; apply propext
      constructor
      · rintro ⟨_, ⟨qr, qc⟩, hq, k, hk, hr, hc⟩
        simp only [Finset.mem_Ico] at hk
        dsimp only at hr hc
        have hqr : qr = r := Fin.ext (by omega)
        subst hqr
        refine ⟨qc, ?_, by simp [hq]⟩
        change qc.val < c.val; omega
      · rintro ⟨qc, hlt, hq⟩
        simp only [decide_eq_true_eq] at hq
        refine ⟨hmem, (r, qc), hq, c.val - qc.val, ?_, ?_, ?_⟩
        · simp only [Finset.mem_Ico]; have := c.isLt; change qc.val < c.val at hlt; omega
        · simp
        · dsimp only; change qc.val < c.val at hlt; omega
    · congr 1; apply propext
      constructor
      · rintro ⟨_, ⟨qr, qc⟩, hq, k, hk, hr, hc⟩
        simp only [Finset.mem_Ico] at hk
        dsimp only at hr hc
        have hqr : qr = r := Fin.ext (by omega)
        subst hqr
        refine ⟨qc, ?_, by simp [hq]⟩
        change c.val < qc.val; omega
      · rintro ⟨qc, hlt, hq⟩
        simp only [decide_eq_true_eq] at hq
        refine ⟨hmem, (r, qc), hq, qc.val - c.val, ?_, ?_, ?_⟩
        · simp only [Finset.mem_Ico]; have := qc.isLt; change c.val < qc.val at hlt; omega
        · simp
        · dsimp only; change c.val < qc.val at hlt; omega

lemma colMoves_eq_sum {n : ℕ} (s : Finset (Square n)) :
    colMoves s = ∑ c : Fin n, lineMoves n (fun r => occ s (r, c)) := by
  classical
  unfold colMoves lineMoves occ
  rw [Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro r _
  by_cases hmem : (r, c) ∈ s
  · simp [hmem, canArrive]
  · simp only [hmem, decide_false, Bool.false_eq_true, ↓reduceIte]
    congr 1
    · congr 1; apply propext
      constructor
      · rintro ⟨_, ⟨qr, qc⟩, hq, k, hk, hr, hc⟩
        simp only [Finset.mem_Ico] at hk
        dsimp only at hr hc
        have hqc : qc = c := Fin.ext (by omega)
        subst hqc
        refine ⟨qr, ?_, by simp [hq]⟩
        change qr.val < r.val; omega
      · rintro ⟨qr, hlt, hq⟩
        simp only [decide_eq_true_eq] at hq
        refine ⟨hmem, (qr, c), hq, r.val - qr.val, ?_, ?_, ?_⟩
        · simp only [Finset.mem_Ico]; have := r.isLt; change qr.val < r.val at hlt; omega
        · dsimp only; change qr.val < r.val at hlt; omega
        · simp
    · congr 1; apply propext
      constructor
      · rintro ⟨_, ⟨qr, qc⟩, hq, k, hk, hr, hc⟩
        simp only [Finset.mem_Ico] at hk
        dsimp only at hr hc
        have hqc : qc = c := Fin.ext (by omega)
        subst hqc
        refine ⟨qr, ?_, by simp [hq]⟩
        change r.val < qr.val; omega
      · rintro ⟨qr, hlt, hq⟩
        simp only [decide_eq_true_eq] at hq
        refine ⟨hmem, (qr, c), hq, qr.val - r.val, ?_, ?_, ?_⟩
        · simp only [Finset.mem_Ico]; have := qr.isLt; change r.val < qr.val at hlt; omega
        · dsimp only; change r.val < qr.val at hlt; omega
        · simp

noncomputable def mainDiagTop {n : ℕ} (s : Finset (Square n)) (k : Fin n) :
    Fin (n - k.val) → Bool :=
  fun i => occ s (⟨i.val, by omega⟩, ⟨k.val + i.val, by omega⟩)

noncomputable def mainDiagBot {n : ℕ} (s : Finset (Square n)) (k : Fin (n - 1)) :
    Fin (n - 1 - k.val) → Bool :=
  fun i => occ s (⟨k.val + 1 + i.val, by omega⟩, ⟨i.val, by omega⟩)

lemma mainMoves_eq_sum {n : ℕ} (s : Finset (Square n)) :
    mainMoves s =
      (∑ k : Fin n, lineMoves (n - k.val) (mainDiagTop s k)) +
      (∑ k : Fin (n - 1), lineMoves (n - 1 - k.val) (mainDiagBot s k)) := by
  classical
  unfold mainMoves
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Square n => p.1.val ≤ p.2.val)]
  congr 1
  · -- Top-right half: p.1.val ≤ p.2.val
    unfold lineMoves mainDiagTop occ
    rw [← Fintype.sum_sigma']
    refine Finset.sum_bij
      (fun (p : Square n) (hp : p ∈ Finset.univ.filter (fun p : Square n => p.1.val ≤ p.2.val)) =>
        (⟨⟨p.2.val - p.1.val, by have := p.2.isLt; omega⟩,
          ⟨p.1.val, by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp; dsimp only; have := p.2.isLt; omega⟩⟩ :
          Σ k : Fin n, Fin (n - k.val)))
      (fun _ _ => Finset.mem_univ _)
      (fun p₁ hp₁ p₂ hp₂ heq => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        have h1 : p₁.2.val - p₁.1.val = p₂.2.val - p₂.1.val := by
          have := congrArg (fun x => x.1.val) heq; exact this
        have h2 : p₁.1.val = p₂.1.val := by
          have := congrArg (fun x => x.2.val) heq; exact this
        exact Prod.ext (Fin.ext h2) (Fin.ext (by omega)))
      (fun ⟨k, i⟩ _ => by
        refine ⟨(⟨i.val, by omega⟩, ⟨k.val + i.val, by omega⟩), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · apply Sigma.ext
          · apply Fin.ext; dsimp only; omega
          · exact (Fin.heq_ext_iff (by dsimp only; omega)).mpr rfl)
      (fun p hp => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have hpeq : (⟨p.1.val, by omega⟩, ⟨p.2.val - p.1.val + p.1.val, by omega⟩) = p := by
          exact Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp only; omega))
        by_cases hmem : p ∈ s
        · simp [hpeq, hmem, canArrive]
        · simp only [hpeq, hmem, decide_false, Bool.false_eq_true, ↓reduceIte]
          congr 1
          · congr 1; apply propext
            constructor
            · rintro ⟨_, ⟨qr, qc⟩, hq, step, hstep, hr, hc⟩
              simp only [Finset.mem_Ico] at hstep
              dsimp only at hr hc
              refine ⟨⟨qr.val, by omega⟩, ?_, ?_⟩
              · change qr.val < p.1.val; omega
              · simp only [decide_eq_true_eq]
                have hqeq : (⟨qr.val, by omega⟩, ⟨p.2.val - p.1.val + qr.val, by omega⟩) = (qr, qc) :=
                  Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp only; omega))
                rw [hqeq]; exact hq
            · rintro ⟨j, hlt, hq⟩
              simp only [decide_eq_true_eq] at hq
              change j.val < p.1.val at hlt
              refine ⟨hmem, _, hq, p.1.val - j.val, ?_, ?_, ?_⟩
              · simp only [Finset.mem_Ico]; have := p.1.isLt; omega
              · dsimp only; omega
              · dsimp only; omega
          · congr 1; apply propext
            constructor
            · rintro ⟨_, ⟨qr, qc⟩, hq, step, hstep, hr, hc⟩
              simp only [Finset.mem_Ico] at hstep
              dsimp only at hr hc
              refine ⟨⟨qr.val, by have := qc.isLt; omega⟩, ?_, ?_⟩
              · change p.1.val < qr.val; omega
              · simp only [decide_eq_true_eq]
                have hqeq : (⟨qr.val, by omega⟩, ⟨p.2.val - p.1.val + qr.val, by omega⟩) = (qr, qc) :=
                  Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp only; omega))
                rw [hqeq]; exact hq
            · rintro ⟨j, hlt, hq⟩
              simp only [decide_eq_true_eq] at hq
              change p.1.val < j.val at hlt
              refine ⟨hmem, _, hq, j.val - p.1.val, ?_, ?_, ?_⟩
              · simp only [Finset.mem_Ico]; have := j.isLt; omega
              · dsimp only; omega
              · dsimp only; omega)
  · -- Bottom-left half: ¬(p.1.val ≤ p.2.val), i.e. p.2.val < p.1.val
    unfold lineMoves mainDiagBot occ
    rw [← Fintype.sum_sigma']
    refine Finset.sum_bij
      (fun (p : Square n) (hp : p ∈ Finset.univ.filter (fun p : Square n => ¬p.1.val ≤ p.2.val)) =>
        (⟨⟨p.1.val - p.2.val - 1, by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp; have := p.1.isLt; omega⟩,
          ⟨p.2.val, by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp; dsimp only; have := p.1.isLt; omega⟩⟩ :
          Σ k : Fin (n - 1), Fin (n - 1 - k.val)))
      (fun _ _ => Finset.mem_univ _)
      (fun p₁ hp₁ p₂ hp₂ heq => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        have h1 : p₁.1.val - p₁.2.val - 1 = p₂.1.val - p₂.2.val - 1 := by
          have := congrArg (fun x => x.1.val) heq; exact this
        have h2 : p₁.2.val = p₂.2.val := by
          have := congrArg (fun x => x.2.val) heq; exact this
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext h2))
      (fun ⟨k, i⟩ _ => by
        refine ⟨(⟨k.val + 1 + i.val, by omega⟩, ⟨i.val, by omega⟩), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · apply Sigma.ext
          · apply Fin.ext; dsimp only; omega
          · exact (Fin.heq_ext_iff (by dsimp only; omega)).mpr rfl)
      (fun p hp => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have hpeq : (⟨p.1.val - p.2.val - 1 + 1 + p.2.val, by omega⟩, ⟨p.2.val, by omega⟩) = p := by
          exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext rfl)
        by_cases hmem : p ∈ s
        · simp [hpeq, hmem, canArrive]
        · simp only [hpeq, hmem, decide_false, Bool.false_eq_true, ↓reduceIte]
          congr 1
          · congr 1; apply propext
            constructor
            · rintro ⟨_, ⟨qr, qc⟩, hq, step, hstep, hr, hc⟩
              simp only [Finset.mem_Ico] at hstep
              dsimp only at hr hc
              refine ⟨⟨qc.val, by omega⟩, ?_, ?_⟩
              · change qc.val < p.2.val; omega
              · simp only [decide_eq_true_eq]
                have hqeq : (⟨p.1.val - p.2.val - 1 + 1 + qc.val, by omega⟩, ⟨qc.val, by omega⟩) = (qr, qc) :=
                  Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext rfl)
                rw [hqeq]; exact hq
            · rintro ⟨j, hlt, hq⟩
              simp only [decide_eq_true_eq] at hq
              change j.val < p.2.val at hlt
              refine ⟨hmem, _, hq, p.2.val - j.val, ?_, ?_, ?_⟩
              · simp only [Finset.mem_Ico]; have := p.2.isLt; omega
              · dsimp only; omega
              · dsimp only; omega
          · congr 1; apply propext
            constructor
            · rintro ⟨_, ⟨qr, qc⟩, hq, step, hstep, hr, hc⟩
              simp only [Finset.mem_Ico] at hstep
              dsimp only at hr hc
              refine ⟨⟨qc.val, by have := qr.isLt; omega⟩, ?_, ?_⟩
              · change p.2.val < qc.val; omega
              · simp only [decide_eq_true_eq]
                have hqeq : (⟨p.1.val - p.2.val - 1 + 1 + qc.val, by omega⟩, ⟨qc.val, by omega⟩) = (qr, qc) :=
                  Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext rfl)
                rw [hqeq]; exact hq
            · rintro ⟨j, hlt, hq⟩
              simp only [decide_eq_true_eq] at hq
              change p.2.val < j.val at hlt
              refine ⟨hmem, _, hq, j.val - p.2.val, ?_, ?_, ?_⟩
              · simp only [Finset.mem_Ico]; have := j.isLt; omega
              · dsimp only; omega
              · dsimp only; omega)

def flipH {n : ℕ} (s : Finset (Square n)) : Finset (Square n) :=
  s.image (fun p => (p.1, p.2.rev))

lemma mem_flipH {n : ℕ} (s : Finset (Square n)) (p : Square n) :
    p ∈ flipH s ↔ (p.1, p.2.rev) ∈ s := by
  unfold flipH
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨q, hq, hqp⟩
    have : q = (p.1, p.2.rev) := by
      rcases q with ⟨qr, qc⟩
      rcases p with ⟨pr, pc⟩
      simp only [Prod.mk.injEq] at hqp
      exact Prod.ext hqp.1 (by rw [← hqp.2, Fin.rev_rev])
    rwa [← this]
  · intro h
    exact ⟨(p.1, p.2.rev), h, by simp⟩

lemma antiMoves_eq_mainMoves_flipH {n : ℕ} (s : Finset (Square n)) :
    antiMoves s = mainMoves (flipH s) := by
  classical
  unfold antiMoves mainMoves
  refine Finset.sum_bij (fun p _ => (p.1, p.2.rev)) (fun _ _ => Finset.mem_univ _)
    (fun p₁ _ p₂ _ h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (Fin.rev_injective h.2))
    (fun p _ => ⟨(p.1, p.2.rev), Finset.mem_univ _, by simp⟩)
    (fun p _ => by
      congr 1
      · congr 1; apply propext
        unfold canArrive
        rw [mem_flipH]
        simp only [Fin.rev_rev, Fin.val_rev]
        constructor
        · rintro ⟨hmem, q, hq, k, hk, hr, hc⟩
          refine ⟨hmem, (q.1, q.2.rev), (mem_flipH s _).mpr (by simpa using hq), k, hk, hr, ?_⟩
          dsimp only at hc ⊢; rw [Fin.val_rev]; have := q.2.isLt; have := p.2.isLt; omega
        · rintro ⟨hmem, q, hq, k, hk, hr, hc⟩
          refine ⟨hmem, (q.1, q.2.rev), (mem_flipH s q).mp hq, k, hk, hr, ?_⟩
          dsimp only at hc ⊢; rw [Fin.val_rev]; have := q.2.isLt; have := p.2.isLt; omega
      · congr 1; apply propext
        unfold canArrive
        rw [mem_flipH]
        simp only [Fin.rev_rev, Fin.val_rev]
        constructor
        · rintro ⟨hmem, q, hq, k, hk, hr, hc⟩
          refine ⟨hmem, (q.1, q.2.rev), (mem_flipH s _).mpr (by simpa using hq), k, hk, hr, ?_⟩
          dsimp only at hc ⊢; rw [Fin.val_rev]; have := q.2.isLt; have := p.2.isLt; omega
        · rintro ⟨hmem, q, hq, k, hk, hr, hc⟩
          refine ⟨hmem, (q.1, q.2.rev), (mem_flipH s q).mp hq, k, hk, hr, ?_⟩
          dsimp only at hc ⊢; rw [Fin.val_rev]; have := q.2.isLt; have := p.2.isLt; omega)

noncomputable def emp {n : ℕ} (s : Finset (Square n)) (p : Square n) : ℕ :=
  if occ s p then 0 else 1

noncomputable def eqOcc {n : ℕ} (s : Finset (Square n)) (p q : Square n) : ℕ :=
  if occ s p = occ s q then 1 else 0

def bEdge (n : ℕ) (hn : 4 ≤ n) (f : Fin n → Bool) : ℕ :=
  (if f ⟨0, by omega⟩ then 0 else 1) +
  (if f ⟨1, by omega⟩ then 0 else if f ⟨0, by omega⟩ then 2 else 1) +
  (∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i => 2 ≤ i.val ∧ i.val ≤ n - 3),
    if f i then 0 else 2) +
  (if f ⟨n - 2, by omega⟩ then 0 else if f ⟨n - 1, by omega⟩ then 2 else 1) +
  (if f ⟨n - 1, by omega⟩ then 0 else 1)

lemma sum_diag_weights (n : ℕ) (hn : 4 ≤ n) :
    4 * (n - 2) +
    (∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k => 1 ≤ k.val ∧ k.val ≤ n - 3), 4 * (n - k.val - 2)) +
    (∑ k ∈ (Finset.univ : Finset (Fin (n - 1))).filter (fun k => k.val ≤ n - 4), 4 * (n - 1 - k.val - 2)) =
    4 * (n - 2) ^ 2 := by
  have h1 : ∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k => 1 ≤ k.val ∧ k.val ≤ n - 3),
      4 * (n - k.val - 2) = ∑ j ∈ Finset.range (n - 3), 4 * (j + 1) := by
    refine Finset.sum_bij (fun k _ => n - 3 - k.val)
      (fun k hk => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk; simp only [Finset.mem_range]; omega)
      (fun k₁ hk₁ k₂ hk₂ heq => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
        exact Fin.ext (by omega))
      (fun j hj => by
        simp only [Finset.mem_range] at hj
        refine ⟨⟨n - 3 - j, by omega⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · dsimp only; omega)
      (fun k hk => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk; congr 1; omega)
  have h2 : ∑ k ∈ (Finset.univ : Finset (Fin (n - 1))).filter (fun k => k.val ≤ n - 4),
      4 * (n - 1 - k.val - 2) = ∑ j ∈ Finset.range (n - 3), 4 * (j + 1) := by
    refine Finset.sum_bij (fun k _ => n - 4 - k.val)
      (fun k hk => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk; simp only [Finset.mem_range]; omega)
      (fun k₁ hk₁ k₂ hk₂ heq => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
        exact Fin.ext (by omega))
      (fun j hj => by
        simp only [Finset.mem_range] at hj
        refine ⟨⟨n - 4 - j, by omega⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · dsimp only; omega)
      (fun k hk => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk; congr 1; omega)
  rw [h1, h2]
  have hsum : ∀ m : ℕ, 2 * ∑ j ∈ Finset.range m, 4 * (j + 1) = 4 * m * (m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have h3 := hsum (n - 3)
  have hsq : 4 * (n - 2) ^ 2 = 4 * (n - 2) + 4 * (n - 3) * (n - 3 + 1) := by
    zify [hn, (by omega : 2 ≤ n), (by omega : 3 ≤ n)]
    ring
  omega

lemma rowMoves_bound {n : ℕ} (hn : 7 ≤ n) (s : Finset (Square n)) :
    2 * rowMoves s +
    2 * (∑ r ∈ (Finset.univ : Finset (Fin n)).filter (fun r => 1 ≤ r.val ∧ r.val ≤ n - 2),
          (emp s (r, ⟨0, by omega⟩) + emp s (r, ⟨n - 1, by omega⟩))) +
    2 * (eqOcc s (⟨1, by omega⟩, ⟨0, by omega⟩) (⟨1, by omega⟩, ⟨1, by omega⟩) +
         eqOcc s (⟨1, by omega⟩, ⟨n - 1, by omega⟩) (⟨1, by omega⟩, ⟨n - 2, by omega⟩) +
         eqOcc s (⟨n - 2, by omega⟩, ⟨0, by omega⟩) (⟨n - 2, by omega⟩, ⟨1, by omega⟩) +
         eqOcc s (⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩) (⟨n - 2, by omega⟩, ⟨n - 2, by omega⟩))
    ≤ 4 * (n - 2) ^ 2 +
      2 * bEdge n (by omega) (fun c => occ s (⟨0, by omega⟩, c)) +
      2 * bEdge n (by omega) (fun c => occ s (⟨n - 1, by omega⟩, c)) := by
  rw [rowMoves_eq_sum]
  set F : Fin n → ℕ := fun r => lineMoves n (fun c => occ s (r, c))
  have hpart : (Finset.univ : Finset (Fin n)) =
      {⟨0, by omega⟩, ⟨n - 1, by omega⟩} ∪
      (Finset.univ : Finset (Fin n)).filter (fun r => 1 ≤ r.val ∧ r.val ≤ n - 2) := by
    ext r
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_filter, true_and, true_iff, Fin.ext_iff]
    have := r.isLt; omega
  have hdisj : Disjoint
      ({⟨0, by omega⟩, ⟨n - 1, by omega⟩} : Finset (Fin n))
      ((Finset.univ : Finset (Fin n)).filter (fun r => 1 ≤ r.val ∧ r.val ≤ n - 2)) := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr2
    rcases hr1 with rfl | rfl <;> simp at hr2 <;> omega
  have hsplit : ∑ r : Fin n, F r =
      F ⟨0, by omega⟩ + F ⟨n - 1, by omega⟩ +
      ∑ r ∈ (Finset.univ : Finset (Fin n)).filter (fun r => 1 ≤ r.val ∧ r.val ≤ n - 2), F r := by
    conv_lhs => rw [hpart]
    rw [Finset.sum_union hdisj, Finset.sum_insert, Finset.sum_singleton]
    · simp [Fin.ext_iff]; omega
  rw [hsplit]
  have hb0 : F ⟨0, by omega⟩ ≤ bEdge n (by omega) (fun c => occ s (⟨0, by omega⟩, c)) :=
    lineMoves_border_le n (by omega) _
  have hbn : F ⟨n - 1, by omega⟩ ≤ bEdge n (by omega) (fun c => occ s (⟨n - 1, by omega⟩, c)) :=
    lineMoves_border_le n (by omega) _
  have hint :
      2 * (∑ r ∈ (Finset.univ : Finset (Fin n)).filter (fun r => 1 ≤ r.val ∧ r.val ≤ n - 2), F r) +
      2 * (∑ r ∈ (Finset.univ : Finset (Fin n)).filter (fun r => 1 ≤ r.val ∧ r.val ≤ n - 2),
            (emp s (r, ⟨0, by omega⟩) + emp s (r, ⟨n - 1, by omega⟩))) +
      2 * (eqOcc s (⟨1, by omega⟩, ⟨0, by omega⟩) (⟨1, by omega⟩, ⟨1, by omega⟩) +
           eqOcc s (⟨1, by omega⟩, ⟨n - 1, by omega⟩) (⟨1, by omega⟩, ⟨n - 2, by omega⟩) +
           eqOcc s (⟨n - 2, by omega⟩, ⟨0, by omega⟩) (⟨n - 2, by omega⟩, ⟨1, by omega⟩) +
           eqOcc s (⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩) (⟨n - 2, by omega⟩, ⟨n - 2, by omega⟩)) ≤
      4 * (n - 2) ^ 2 := by
    have hsum_le : ∑ r ∈ (Finset.univ : Finset (Fin n)).filter (fun r => 1 ≤ r.val ∧ r.val ≤ n - 2),
        (2 * F r + 2 * (emp s (r, ⟨0, by omega⟩) + emp s (r, ⟨n - 1, by omega⟩)) +
         if r.val = 1 ∨ r.val = n - 2 then 2 * lineS n (by omega) (fun c => occ s (r, c)) else 0) ≤
        ∑ r ∈ (Finset.univ : Finset (Fin n)).filter (fun r => 1 ≤ r.val ∧ r.val ≤ n - 2),
          (4 * (n - 2)) := by
      apply Finset.sum_le_sum
      intro r _
      split_ifs
      · have := lineMoves_le_seven n hn (fun c => occ s (r, c))
        unfold lineE emp at *
        dsimp only [F] at *; omega
      · have := lineMoves_le_five n (by omega) (fun c => occ s (r, c))
        unfold lineE emp at *
        dsimp only [F] at *; omega
    have hcard : ((Finset.univ : Finset (Fin n)).filter (fun r => 1 ≤ r.val ∧ r.val ≤ n - 2)).card = n - 2 := by
      have hbij : ((Finset.univ : Finset (Fin n)).filter (fun r => 1 ≤ r.val ∧ r.val ≤ n - 2)).card =
          (Finset.Icc 1 (n - 2)).card := by
        refine Finset.card_bij (fun r _ => r.val)
          (fun r hr => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr; simp [Finset.mem_Icc]; omega)
          (fun r₁ _ r₂ _ h => Fin.ext h)
          (fun j hj => by simp only [Finset.mem_Icc] at hj; exact ⟨⟨j, by omega⟩, by simp; omega, rfl⟩)
      rw [hbij, Nat.card_Icc]; omega
    rw [Finset.sum_const, hcard, smul_eq_mul] at hsum_le
    have hS : ∑ r ∈ (Finset.univ : Finset (Fin n)).filter (fun r => 1 ≤ r.val ∧ r.val ≤ n - 2),
        (if r.val = 1 ∨ r.val = n - 2 then 2 * lineS n (by omega) (fun c => occ s (r, c)) else 0) =
        2 * (eqOcc s (⟨1, by omega⟩, ⟨0, by omega⟩) (⟨1, by omega⟩, ⟨1, by omega⟩) +
             eqOcc s (⟨1, by omega⟩, ⟨n - 1, by omega⟩) (⟨1, by omega⟩, ⟨n - 2, by omega⟩) +
             eqOcc s (⟨n - 2, by omega⟩, ⟨0, by omega⟩) (⟨n - 2, by omega⟩, ⟨1, by omega⟩) +
             eqOcc s (⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩) (⟨n - 2, by omega⟩, ⟨n - 2, by omega⟩)) := by
      rw [← Finset.sum_filter]
      have hf : ((Finset.univ : Finset (Fin n)).filter (fun r => 1 ≤ r.val ∧ r.val ≤ n - 2)).filter
          (fun r => r.val = 1 ∨ r.val = n - 2) = {⟨1, by omega⟩, ⟨n - 2, by omega⟩} := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [hf, Finset.sum_insert, Finset.sum_singleton]
      · unfold lineS eqOcc; dsimp only; omega
      · simp [Fin.ext_iff]; omega
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_le
    rw [hS] at hsum_le
    have hsq : (n - 2) * (4 * (n - 2)) = 4 * (n - 2) ^ 2 := by ring
    omega
  omega

lemma colMoves_bound {n : ℕ} (hn : 7 ≤ n) (s : Finset (Square n)) :
    2 * colMoves s +
    2 * (∑ c ∈ (Finset.univ : Finset (Fin n)).filter (fun c => 1 ≤ c.val ∧ c.val ≤ n - 2),
          (emp s (⟨0, by omega⟩, c) + emp s (⟨n - 1, by omega⟩, c))) +
    2 * (eqOcc s (⟨0, by omega⟩, ⟨1, by omega⟩) (⟨1, by omega⟩, ⟨1, by omega⟩) +
         eqOcc s (⟨n - 1, by omega⟩, ⟨1, by omega⟩) (⟨n - 2, by omega⟩, ⟨1, by omega⟩) +
         eqOcc s (⟨0, by omega⟩, ⟨n - 2, by omega⟩) (⟨1, by omega⟩, ⟨n - 2, by omega⟩) +
         eqOcc s (⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩) (⟨n - 2, by omega⟩, ⟨n - 2, by omega⟩))
    ≤ 4 * (n - 2) ^ 2 +
      2 * bEdge n (by omega) (fun r => occ s (r, ⟨0, by omega⟩)) +
      2 * bEdge n (by omega) (fun r => occ s (r, ⟨n - 1, by omega⟩)) := by
  rw [colMoves_eq_sum]
  set F : Fin n → ℕ := fun c => lineMoves n (fun r => occ s (r, c))
  have hpart : (Finset.univ : Finset (Fin n)) =
      {⟨0, by omega⟩, ⟨n - 1, by omega⟩} ∪
      (Finset.univ : Finset (Fin n)).filter (fun c => 1 ≤ c.val ∧ c.val ≤ n - 2) := by
    ext c
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_filter, true_and, true_iff, Fin.ext_iff]
    have := c.isLt; omega
  have hdisj : Disjoint
      ({⟨0, by omega⟩, ⟨n - 1, by omega⟩} : Finset (Fin n))
      ((Finset.univ : Finset (Fin n)).filter (fun c => 1 ≤ c.val ∧ c.val ≤ n - 2)) := by
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc2
    rcases hc1 with rfl | rfl <;> simp at hc2 <;> omega
  have hsplit : ∑ c : Fin n, F c =
      F ⟨0, by omega⟩ + F ⟨n - 1, by omega⟩ +
      ∑ c ∈ (Finset.univ : Finset (Fin n)).filter (fun c => 1 ≤ c.val ∧ c.val ≤ n - 2), F c := by
    conv_lhs => rw [hpart]
    rw [Finset.sum_union hdisj, Finset.sum_insert, Finset.sum_singleton]
    · simp [Fin.ext_iff]; omega
  rw [hsplit]
  have hb0 : F ⟨0, by omega⟩ ≤ bEdge n (by omega) (fun r => occ s (r, ⟨0, by omega⟩)) :=
    lineMoves_border_le n (by omega) _
  have hbn : F ⟨n - 1, by omega⟩ ≤ bEdge n (by omega) (fun r => occ s (r, ⟨n - 1, by omega⟩)) :=
    lineMoves_border_le n (by omega) _
  have hint :
      2 * (∑ c ∈ (Finset.univ : Finset (Fin n)).filter (fun c => 1 ≤ c.val ∧ c.val ≤ n - 2), F c) +
      2 * (∑ c ∈ (Finset.univ : Finset (Fin n)).filter (fun c => 1 ≤ c.val ∧ c.val ≤ n - 2),
            (emp s (⟨0, by omega⟩, c) + emp s (⟨n - 1, by omega⟩, c))) +
      2 * (eqOcc s (⟨0, by omega⟩, ⟨1, by omega⟩) (⟨1, by omega⟩, ⟨1, by omega⟩) +
           eqOcc s (⟨n - 1, by omega⟩, ⟨1, by omega⟩) (⟨n - 2, by omega⟩, ⟨1, by omega⟩) +
           eqOcc s (⟨0, by omega⟩, ⟨n - 2, by omega⟩) (⟨1, by omega⟩, ⟨n - 2, by omega⟩) +
           eqOcc s (⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩) (⟨n - 2, by omega⟩, ⟨n - 2, by omega⟩)) ≤
      4 * (n - 2) ^ 2 := by
    have hsum_le : ∑ c ∈ (Finset.univ : Finset (Fin n)).filter (fun c => 1 ≤ c.val ∧ c.val ≤ n - 2),
        (2 * F c + 2 * (emp s (⟨0, by omega⟩, c) + emp s (⟨n - 1, by omega⟩, c)) +
         if c.val = 1 ∨ c.val = n - 2 then 2 * lineS n (by omega) (fun r => occ s (r, c)) else 0) ≤
        ∑ c ∈ (Finset.univ : Finset (Fin n)).filter (fun c => 1 ≤ c.val ∧ c.val ≤ n - 2),
          (4 * (n - 2)) := by
      apply Finset.sum_le_sum
      intro c _
      split_ifs
      · have := lineMoves_le_seven n hn (fun r => occ s (r, c))
        unfold lineE emp at *
        dsimp only [F] at *; omega
      · have := lineMoves_le_five n (by omega) (fun r => occ s (r, c))
        unfold lineE emp at *
        dsimp only [F] at *; omega
    have hcard : ((Finset.univ : Finset (Fin n)).filter (fun c => 1 ≤ c.val ∧ c.val ≤ n - 2)).card = n - 2 := by
      have hbij : ((Finset.univ : Finset (Fin n)).filter (fun c => 1 ≤ c.val ∧ c.val ≤ n - 2)).card =
          (Finset.Icc 1 (n - 2)).card := by
        refine Finset.card_bij (fun c _ => c.val)
          (fun c hc => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc; simp [Finset.mem_Icc]; omega)
          (fun c₁ _ c₂ _ h => Fin.ext h)
          (fun j hj => by simp only [Finset.mem_Icc] at hj; exact ⟨⟨j, by omega⟩, by simp; omega, rfl⟩)
      rw [hbij, Nat.card_Icc]; omega
    rw [Finset.sum_const, hcard, smul_eq_mul] at hsum_le
    have hS : ∑ c ∈ (Finset.univ : Finset (Fin n)).filter (fun c => 1 ≤ c.val ∧ c.val ≤ n - 2),
        (if c.val = 1 ∨ c.val = n - 2 then 2 * lineS n (by omega) (fun r => occ s (r, c)) else 0) =
        2 * (eqOcc s (⟨0, by omega⟩, ⟨1, by omega⟩) (⟨1, by omega⟩, ⟨1, by omega⟩) +
             eqOcc s (⟨n - 1, by omega⟩, ⟨1, by omega⟩) (⟨n - 2, by omega⟩, ⟨1, by omega⟩) +
             eqOcc s (⟨0, by omega⟩, ⟨n - 2, by omega⟩) (⟨1, by omega⟩, ⟨n - 2, by omega⟩) +
             eqOcc s (⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩) (⟨n - 2, by omega⟩, ⟨n - 2, by omega⟩)) := by
      rw [← Finset.sum_filter]
      have hf : ((Finset.univ : Finset (Fin n)).filter (fun c => 1 ≤ c.val ∧ c.val ≤ n - 2)).filter
          (fun c => c.val = 1 ∨ c.val = n - 2) = {⟨1, by omega⟩, ⟨n - 2, by omega⟩} := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [hf, Finset.sum_insert, Finset.sum_singleton]
      · unfold lineS eqOcc; dsimp only; omega
      · simp [Fin.ext_iff]; omega
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_le
    rw [hS] at hsum_le
    have hsq : (n - 2) * (4 * (n - 2)) = 4 * (n - 2) ^ 2 := by ring
    omega
  omega

lemma mainMoves_bound {n : ℕ} (hn : 7 ≤ n) (s : Finset (Square n)) :
    2 * mainMoves s +
    2 * (emp s (⟨0, by omega⟩, ⟨0, by omega⟩) + emp s (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩)) +
    2 * (eqOcc s (⟨0, by omega⟩, ⟨0, by omega⟩) (⟨1, by omega⟩, ⟨1, by omega⟩) +
         eqOcc s (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩) (⟨n - 2, by omega⟩, ⟨n - 2, by omega⟩)) +
    (∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k => 1 ≤ k.val ∧ k.val ≤ n - 3),
      diagWeight (n - k.val) * (emp s (⟨0, by omega⟩, k) + emp s (⟨n - 1 - k.val, by omega⟩, ⟨n - 1, by omega⟩))) +
    (∑ k ∈ (Finset.univ : Finset (Fin (n - 1))).filter (fun k => k.val ≤ n - 4),
      diagWeight (n - 1 - k.val) * (emp s (⟨k.val + 1, by omega⟩, ⟨0, by omega⟩) + emp s (⟨n - 1, by omega⟩, ⟨n - 2 - k.val, by omega⟩)))
    ≤ 4 * (n - 2) ^ 2 +
      2 * (if occ s (⟨0, by omega⟩, ⟨n - 2, by omega⟩) ≠ occ s (⟨1, by omega⟩, ⟨n - 1, by omega⟩) then 1 else 0) +
      2 * (if occ s (⟨n - 2, by omega⟩, ⟨0, by omega⟩) ≠ occ s (⟨n - 1, by omega⟩, ⟨1, by omega⟩) then 1 else 0) := by
  rw [mainMoves_eq_sum]
  -- Split Top sum: k = 0, k = n - 2, k = n - 1, and 1 ≤ k ≤ n - 3
  have hpartT : (Finset.univ : Finset (Fin n)) =
      {⟨0, by omega⟩, ⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩} ∪
      (Finset.univ : Finset (Fin n)).filter (fun k => 1 ≤ k.val ∧ k.val ≤ n - 3) := by
    ext k
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_filter, true_and, true_iff, Fin.ext_iff]
    have := k.isLt; omega
  have hdisjT : Disjoint
      ({⟨0, by omega⟩, ⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩} : Finset (Fin n))
      ((Finset.univ : Finset (Fin n)).filter (fun k => 1 ≤ k.val ∧ k.val ≤ n - 3)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk2
    rcases hk1 with rfl | rfl | rfl <;> simp at hk2 <;> omega
  have hsplitT : ∑ k : Fin n, lineMoves (n - k.val) (mainDiagTop s k) =
      lineMoves (n - 0) (mainDiagTop s ⟨0, by omega⟩) +
      lineMoves (n - (n - 2)) (mainDiagTop s ⟨n - 2, by omega⟩) +
      lineMoves (n - (n - 1)) (mainDiagTop s ⟨n - 1, by omega⟩) +
      ∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k => 1 ≤ k.val ∧ k.val ≤ n - 3),
        lineMoves (n - k.val) (mainDiagTop s k) := by
    conv_lhs => rw [hpartT]
    rw [Finset.sum_union hdisjT, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · dsimp only; omega
    · simp [Fin.ext_iff]; omega
    · simp [Fin.ext_iff]; omega
  -- Split Bot sum: k = n - 3, k = n - 2, and k ≤ n - 4
  have hpartB : (Finset.univ : Finset (Fin (n - 1))) =
      {⟨n - 3, by omega⟩, ⟨n - 2, by omega⟩} ∪
      (Finset.univ : Finset (Fin (n - 1))).filter (fun k => k.val ≤ n - 4) := by
    ext k
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_filter, true_and, true_iff, Fin.ext_iff]
    have := k.isLt; omega
  have hdisjB : Disjoint
      ({⟨n - 3, by omega⟩, ⟨n - 2, by omega⟩} : Finset (Fin (n - 1)))
      ((Finset.univ : Finset (Fin (n - 1))).filter (fun k => k.val ≤ n - 4)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk2
    rcases hk1 with rfl | rfl <;> simp at hk2 <;> omega
  have hsplitB : ∑ k : Fin (n - 1), lineMoves (n - 1 - k.val) (mainDiagBot s k) =
      lineMoves (n - 1 - (n - 3)) (mainDiagBot s ⟨n - 3, by omega⟩) +
      lineMoves (n - 1 - (n - 2)) (mainDiagBot s ⟨n - 2, by omega⟩) +
      ∑ k ∈ (Finset.univ : Finset (Fin (n - 1))).filter (fun k => k.val ≤ n - 4),
        lineMoves (n - 1 - k.val) (mainDiagBot s k) := by
    conv_lhs => rw [hpartB]
    rw [Finset.sum_union hdisjB, Finset.sum_insert, Finset.sum_singleton]
    · simp [Fin.ext_iff]; omega
  rw [hsplitT, hsplitB]
  -- Bound main diagonal k = 0
  have hM0 : 2 * lineMoves (n - 0) (mainDiagTop s ⟨0, by omega⟩) +
      2 * (emp s (⟨0, by omega⟩, ⟨0, by omega⟩) + emp s (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩)) +
      2 * (eqOcc s (⟨0, by omega⟩, ⟨0, by omega⟩) (⟨1, by omega⟩, ⟨1, by omega⟩) +
           eqOcc s (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩) (⟨n - 2, by omega⟩, ⟨n - 2, by omega⟩)) ≤
      4 * (n - 2) := by
    have h := lineMoves_le_seven (n - 0) (by omega) (mainDiagTop s ⟨0, by omega⟩)
    unfold lineE lineS mainDiagTop emp eqOcc at *
    have h0 : (⟨0, by omega⟩, ⟨0 + 0, by omega⟩) = ((⟨0, by omega⟩, ⟨0, by omega⟩) : Square n) := by
      ext <;> simp
    have h1 : (⟨1, by omega⟩, ⟨0 + 1, by omega⟩) = ((⟨1, by omega⟩, ⟨1, by omega⟩) : Square n) := by
      ext <;> simp
    have hn1 : (⟨n - 0 - 1, by omega⟩, ⟨0 + (n - 0 - 1), by omega⟩) = ((⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩) : Square n) := by
      ext <;> simp
    have hn2 : (⟨n - 0 - 2, by omega⟩, ⟨0 + (n - 0 - 2), by omega⟩) = ((⟨n - 2, by omega⟩, ⟨n - 2, by omega⟩) : Square n) := by
      ext <;> simp
    simp only [h0, h1, hn1, hn2] at h
    dsimp only at h ⊢
    omega
  -- Length-1 diagonals = 0
  have hT1 : lineMoves (n - (n - 1)) (mainDiagTop s ⟨n - 1, by omega⟩) = 0 :=
    lineMoves_len1 _ (by omega) _
  have hB1 : lineMoves (n - 1 - (n - 2)) (mainDiagBot s ⟨n - 2, by omega⟩) = 0 :=
    lineMoves_len1 _ (by omega) _
  -- Length-2 diagonals
  have hT2 : lineMoves (n - (n - 2)) (mainDiagTop s ⟨n - 2, by omega⟩) =
      if occ s (⟨0, by omega⟩, ⟨n - 2, by omega⟩) ≠ occ s (⟨1, by omega⟩, ⟨n - 1, by omega⟩) then 1 else 0 := by
    rw [lineMoves_len2 _ (by omega)]
    unfold mainDiagTop
    have hp0 : (⟨0, by omega⟩, ⟨n - 2 + 0, by omega⟩) = ((⟨0, by omega⟩, ⟨n - 2, by omega⟩) : Square n) := by
      ext <;> simp
    have hp1 : (⟨1, by omega⟩, ⟨n - 2 + 1, by omega⟩) = ((⟨1, by omega⟩, ⟨n - 1, by omega⟩) : Square n) := by
      ext <;> simp; omega
    dsimp only; rw [hp0, hp1]
  have hB2 : lineMoves (n - 1 - (n - 3)) (mainDiagBot s ⟨n - 3, by omega⟩) =
      if occ s (⟨n - 2, by omega⟩, ⟨0, by omega⟩) ≠ occ s (⟨n - 1, by omega⟩, ⟨1, by omega⟩) then 1 else 0 := by
    rw [lineMoves_len2 _ (by omega)]
    unfold mainDiagBot
    have hp0 : (⟨n - 3 + 1 + 0, by omega⟩, ⟨0, by omega⟩) = ((⟨n - 2, by omega⟩, ⟨0, by omega⟩) : Square n) := by
      ext <;> simp; omega
    have hp1 : (⟨n - 3 + 1 + 1, by omega⟩, ⟨1, by omega⟩) = ((⟨n - 1, by omega⟩, ⟨1, by omega⟩) : Square n) := by
      ext <;> simp; omega
    dsimp only; rw [hp0, hp1]
  -- Interior top diagonals
  have hTint : ∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k => 1 ≤ k.val ∧ k.val ≤ n - 3),
      (2 * lineMoves (n - k.val) (mainDiagTop s k) +
       diagWeight (n - k.val) * (emp s (⟨0, by omega⟩, k) + emp s (⟨n - 1 - k.val, by omega⟩, ⟨n - 1, by omega⟩))) ≤
      ∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k => 1 ≤ k.val ∧ k.val ≤ n - 3),
        (4 * (n - k.val - 2)) := by
    apply Finset.sum_le_sum
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have h := lineMoves_le_weighted (n - k.val) (by omega) (mainDiagTop s k)
    unfold lineE mainDiagTop at h
    unfold emp
    have hp0 : (⟨0, by omega⟩, ⟨k.val + 0, by omega⟩) = ((⟨0, by omega⟩, k) : Square n) := by
      ext <;> simp
    have hp1 : (⟨n - k.val - 1, by omega⟩, ⟨k.val + (n - k.val - 1), by omega⟩) =
        ((⟨n - 1 - k.val, by omega⟩, ⟨n - 1, by omega⟩) : Square n) := by
      ext <;> simp <;> omega
    dsimp only at h
    rw [hp0, hp1] at h
    exact h
  -- Interior bot diagonals
  have hBint : ∑ k ∈ (Finset.univ : Finset (Fin (n - 1))).filter (fun k => k.val ≤ n - 4),
      (2 * lineMoves (n - 1 - k.val) (mainDiagBot s k) +
       diagWeight (n - 1 - k.val) * (emp s (⟨k.val + 1, by omega⟩, ⟨0, by omega⟩) + emp s (⟨n - 1, by omega⟩, ⟨n - 2 - k.val, by omega⟩))) ≤
      ∑ k ∈ (Finset.univ : Finset (Fin (n - 1))).filter (fun k => k.val ≤ n - 4),
        (4 * (n - 1 - k.val - 2)) := by
    apply Finset.sum_le_sum
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have h := lineMoves_le_weighted (n - 1 - k.val) (by omega) (mainDiagBot s k)
    unfold lineE mainDiagBot at h
    unfold emp
    have hp0 : (⟨k.val + 1 + 0, by omega⟩, ⟨0, by omega⟩) = ((⟨k.val + 1, by omega⟩, ⟨0, by omega⟩) : Square n) := by
      ext <;> simp
    have hp1 : (⟨k.val + 1 + (n - 1 - k.val - 1), by omega⟩, ⟨n - 1 - k.val - 1, by omega⟩) =
        ((⟨n - 1, by omega⟩, ⟨n - 2 - k.val, by omega⟩) : Square n) := by
      ext <;> simp <;> omega
    dsimp only at h
    rw [hp0, hp1] at h
    exact h
  have htot := sum_diag_weights n (by omega)
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hTint hBint htot
  omega

lemma occ_flipH {n : ℕ} (s : Finset (Square n)) (p : Square n) :
    occ (flipH s) p = occ s (p.1, p.2.rev) := by
  classical
  unfold occ
  simp [mem_flipH]

lemma emp_flipH {n : ℕ} (s : Finset (Square n)) (p : Square n) :
    emp (flipH s) p = emp s (p.1, p.2.rev) := by
  unfold emp; rw [occ_flipH]

lemma eqOcc_flipH {n : ℕ} (s : Finset (Square n)) (p q : Square n) :
    eqOcc (flipH s) p q = eqOcc s (p.1, p.2.rev) (q.1, q.2.rev) := by
  unfold eqOcc; rw [occ_flipH, occ_flipH]

lemma diag_sum_edge_ge {n : ℕ} (hn : 7 ≤ n) (g : Fin n → ℕ) :
    2 * (∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => 1 ≤ j.val ∧ j.val ≤ n - 2), g j) ≤
    (∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k => 1 ≤ k.val ∧ k.val ≤ n - 3),
      diagWeight (n - k.val) * g k) +
    (∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k => 1 ≤ k.val ∧ k.val ≤ n - 3),
      diagWeight (n - k.val) * g k.rev) := by
  have h1 : ∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k => 1 ≤ k.val ∧ k.val ≤ n - 3),
      diagWeight (n - k.val) * g k =
      ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => 1 ≤ j.val ∧ j.val ≤ n - 2),
      diagWeight (n - j.val) * g j := by
    have hsplit : (Finset.univ : Finset (Fin n)).filter (fun j => 1 ≤ j.val ∧ j.val ≤ n - 2) =
        insert ⟨n - 2, by omega⟩ ((Finset.univ : Finset (Fin n)).filter (fun k => 1 ≤ k.val ∧ k.val ≤ n - 3)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    rw [hsplit, Finset.sum_insert]
    · have hdw : diagWeight (n - (n - 2)) = 0 := by
        have : n - (n - 2) = 2 := by omega
        rw [this]; decide
      dsimp only; rw [hdw, zero_mul, zero_add]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have h2 : ∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k => 1 ≤ k.val ∧ k.val ≤ n - 3),
      diagWeight (n - k.val) * g k.rev =
      ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => 1 ≤ j.val ∧ j.val ≤ n - 2),
      diagWeight (j.val + 1) * g j := by
    have hbij : ∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k => 1 ≤ k.val ∧ k.val ≤ n - 3),
        diagWeight (n - k.val) * g k.rev =
        ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => 2 ≤ j.val ∧ j.val ≤ n - 2),
        diagWeight (j.val + 1) * g j := by
      refine Finset.sum_bij (fun k _ => k.rev)
        (fun k hk => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          rw [Fin.val_rev]; omega)
        (fun k₁ _ k₂ _ h => Fin.rev_injective h)
        (fun j hj => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          refine ⟨j.rev, ?_, Fin.rev_rev j⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [Fin.val_rev]; omega)
        (fun k hk => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          rw [Fin.val_rev]; congr 1; congr 1; omega)
    rw [hbij]
    have hsplit : (Finset.univ : Finset (Fin n)).filter (fun j => 1 ≤ j.val ∧ j.val ≤ n - 2) =
        insert ⟨1, by omega⟩ ((Finset.univ : Finset (Fin n)).filter (fun j => 2 ≤ j.val ∧ j.val ≤ n - 2)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    rw [hsplit, Finset.sum_insert]
    · have hdw : diagWeight (1 + 1) = 0 := by decide
      dsimp only; rw [hdw, zero_mul, zero_add]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [h1, h2, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  have hdw := diagWeight_pair_ge_two n j.val hn hj.1 hj.2
  rw [← add_mul]
  exact Nat.mul_le_mul_right (g j) (by omega)

lemma diag_bot_eq_top_rev {n : ℕ} (hn : 7 ≤ n) (g : Fin n → ℕ) :
    ∑ k ∈ (Finset.univ : Finset (Fin (n - 1))).filter (fun k => k.val ≤ n - 4),
      diagWeight (n - 1 - k.val) * g ⟨k.val + 1, by omega⟩ =
    ∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k => 1 ≤ k.val ∧ k.val ≤ n - 3),
      diagWeight (n - k.val) * g k := by
  refine Finset.sum_bij (fun k hk => ⟨k.val + 1, by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk; omega⟩)
    (fun k hk => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; omega)
    (fun k₁ _ k₂ _ h => by simp only [Fin.mk.injEq] at h; exact Fin.ext (by omega))
    (fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨⟨j.val - 1, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · ext; dsimp only; omega)
    (fun k hk => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      congr 1; congr 1; dsimp only; omega)

lemma diag_bot2_eq_top_rev {n : ℕ} (hn : 7 ≤ n) (g : Fin n → ℕ) :
    ∑ k ∈ (Finset.univ : Finset (Fin (n - 1))).filter (fun k => k.val ≤ n - 4),
      diagWeight (n - 1 - k.val) * g ⟨n - 2 - k.val, by omega⟩ =
    ∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k => 1 ≤ k.val ∧ k.val ≤ n - 3),
      diagWeight (n - k.val) * g k.rev := by
  refine Finset.sum_bij (fun k hk => ⟨k.val + 1, by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk; omega⟩)
    (fun k hk => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; omega)
    (fun k₁ _ k₂ _ h => by simp only [Fin.mk.injEq] at h; exact Fin.ext (by omega))
    (fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨⟨j.val - 1, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · ext; dsimp only; omega)
    (fun k hk => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have hrev : (⟨k.val + 1, by omega⟩ : Fin n).rev = ⟨n - 2 - k.val, by omega⟩ := by
        ext; rw [Fin.val_rev]; dsimp only; omega
      rw [hrev]; congr 1; congr 1; dsimp only; omega)

lemma sum_filter_split_ends {n : ℕ} (hn : 4 ≤ n) (g : Fin n → ℕ) :
    ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i => 1 ≤ i.val ∧ i.val ≤ n - 2), g i =
    g ⟨1, by omega⟩ + g ⟨n - 2, by omega⟩ +
    ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i => 2 ≤ i.val ∧ i.val ≤ n - 3), g i := by
  have hpart : (Finset.univ : Finset (Fin n)).filter (fun i => 1 ≤ i.val ∧ i.val ≤ n - 2) =
      {⟨1, by omega⟩, ⟨n - 2, by omega⟩} ∪
      (Finset.univ : Finset (Fin n)).filter (fun i => 2 ≤ i.val ∧ i.val ≤ n - 3) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    omega
  have hdisj : Disjoint
      ({⟨1, by omega⟩, ⟨n - 2, by omega⟩} : Finset (Fin n))
      ((Finset.univ : Finset (Fin n)).filter (fun i => 2 ≤ i.val ∧ i.val ≤ n - 3)) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi2
    rcases hi1 with rfl | rfl <;> simp at hi2 <;> omega
  conv_lhs => rw [hpart]
  rw [Finset.sum_union hdisj, Finset.sum_insert, Finset.sum_singleton]
  · simp [Fin.ext_iff]; omega

lemma moves_le_ge_seven {n : ℕ} (hn : 7 ≤ n) (s : Finset (Square n)) :
    moves s ≤ 8 * (n - 2) ^ 2 := by
  have h4 := moves_eq_four_dirs s
  have hR := rowMoves_bound hn s
  have hC := colMoves_bound hn s
  have hM := mainMoves_bound hn s
  have hA := mainMoves_bound hn (flipH s)
  rw [← antiMoves_eq_mainMoves_flipH] at hA
  simp only [emp_flipH, eqOcc_flipH, occ_flipH] at hA
  -- Simplify Fin.rev on concrete indices
  have hrev0 : (⟨0, by omega⟩ : Fin n).rev = ⟨n - 1, by omega⟩ := by ext; simp [Fin.val_rev]
  have hrev1 : (⟨1, by omega⟩ : Fin n).rev = ⟨n - 2, by omega⟩ := by ext; simp [Fin.val_rev]
  have hrevn2 : (⟨n - 2, by omega⟩ : Fin n).rev = ⟨1, by omega⟩ := by ext; simp [Fin.val_rev]; omega
  have hrevn1 : (⟨n - 1, by omega⟩ : Fin n).rev = ⟨0, by omega⟩ := by ext; simp [Fin.val_rev]; omega
  simp only [hrev0, hrev1, hrevn2, hrevn1] at hA
  -- Distribute sums in hM and hA
  simp_rw [mul_add, Finset.sum_add_distrib] at hM hA
  -- Combine diagonal weights on the 4 edges
  have hTop := diag_sum_edge_ge hn (fun c => emp s (⟨0, by omega⟩, c))
  have hBot := diag_sum_edge_ge hn (fun c => emp s (⟨n - 1, by omega⟩, c))
  have hLeft := diag_sum_edge_ge hn (fun r => emp s (r, ⟨0, by omega⟩))
  have hRight := diag_sum_edge_ge hn (fun r => emp s (r, ⟨n - 1, by omega⟩))
  rw [← diag_bot_eq_top_rev hn (fun r => emp s (r, ⟨0, by omega⟩))] at hLeft
  rw [← diag_bot2_eq_top_rev hn (fun c => emp s (⟨n - 1, by omega⟩, c))] at hBot
  -- Rewrite the 4 remaining flipped sums in hM / hA to match hTop, hBot, hLeft, hRight
  have hRight_M : ∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k => 1 ≤ k.val ∧ k.val ≤ n - 3),
      diagWeight (n - k.val) * emp s (⟨n - 1 - k.val, by omega⟩, ⟨n - 1, by omega⟩) =
      ∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k => 1 ≤ k.val ∧ k.val ≤ n - 3),
      diagWeight (n - k.val) * emp s (k.rev, ⟨n - 1, by omega⟩) := by
    apply Finset.sum_congr rfl; intro k _
    have : (⟨n - 1 - k.val, by omega⟩ : Fin n) = k.rev := by ext; rw [Fin.val_rev]; dsimp only; omega
    rw [this]
  have hLeft_A : ∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k => 1 ≤ k.val ∧ k.val ≤ n - 3),
      diagWeight (n - k.val) * emp s (⟨n - 1 - k.val, by omega⟩, ⟨0, by omega⟩) =
      ∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k => 1 ≤ k.val ∧ k.val ≤ n - 3),
      diagWeight (n - k.val) * emp s (k.rev, ⟨0, by omega⟩) := by
    apply Finset.sum_congr rfl; intro k _
    have : (⟨n - 1 - k.val, by omega⟩ : Fin n) = k.rev := by ext; rw [Fin.val_rev]; dsimp only; omega
    rw [this]
  have hRight_A : ∑ k ∈ (Finset.univ : Finset (Fin (n - 1))).filter (fun k => k.val ≤ n - 4),
      diagWeight (n - 1 - k.val) * emp s (⟨k.val + 1, by omega⟩, ⟨n - 1, by omega⟩) =
      ∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k => 1 ≤ k.val ∧ k.val ≤ n - 3),
      diagWeight (n - k.val) * emp s (k, ⟨n - 1, by omega⟩) :=
    diag_bot_eq_top_rev hn (fun r => emp s (r, ⟨n - 1, by omega⟩))
  have hBot_A : ∑ k ∈ (Finset.univ : Finset (Fin (n - 1))).filter (fun k => k.val ≤ n - 4),
      diagWeight (n - 1 - k.val) * emp s (⟨n - 1, by omega⟩, (⟨n - 2 - k.val, by omega⟩ : Fin n).rev) =
      ∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k => 1 ≤ k.val ∧ k.val ≤ n - 3),
      diagWeight (n - k.val) * emp s (⟨n - 1, by omega⟩, k) := by
    have : ∑ k ∈ (Finset.univ : Finset (Fin (n - 1))).filter (fun k => k.val ≤ n - 4),
        diagWeight (n - 1 - k.val) * emp s (⟨n - 1, by omega⟩, (⟨n - 2 - k.val, by omega⟩ : Fin n).rev) =
        ∑ k ∈ (Finset.univ : Finset (Fin (n - 1))).filter (fun k => k.val ≤ n - 4),
        diagWeight (n - 1 - k.val) * emp s (⟨n - 1, by omega⟩, ⟨k.val + 1, by omega⟩) := by
      apply Finset.sum_congr rfl; intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have : (⟨n - 2 - k.val, by omega⟩ : Fin n).rev = ⟨k.val + 1, by omega⟩ := by
        ext; rw [Fin.val_rev]; dsimp only; omega
      rw [this]
    rw [this]
    exact diag_bot_eq_top_rev hn (fun c => emp s (⟨n - 1, by omega⟩, c))
  rw [hRight_M] at hM
  rw [hLeft_A, hRight_A, hBot_A] at hA
  -- Split the 4 edge sums in hR, hC, hTop, hBot, hLeft, hRight into ends + middle
  simp_rw [Finset.sum_add_distrib] at hR hC
  rw [sum_filter_split_ends (by omega) (fun r => emp s (r, ⟨0, by omega⟩))] at hR hLeft
  rw [sum_filter_split_ends (by omega) (fun r => emp s (r, ⟨n - 1, by omega⟩))] at hR hRight
  rw [sum_filter_split_ends (by omega) (fun c => emp s (⟨0, by omega⟩, c))] at hC hTop
  rw [sum_filter_split_ends (by omega) (fun c => emp s (⟨n - 1, by omega⟩, c))] at hC hBot
  -- Unfold bEdge in hR and hC
  unfold bEdge at hR hC
  have hmid_eq : ∀ (g : Fin n → Bool),
      ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i => 2 ≤ i.val ∧ i.val ≤ n - 3), (if g i then 0 else 2) =
      2 * ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i => 2 ≤ i.val ∧ i.val ≤ n - 3), (if g i then 0 else 1) := by
    intro g; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; cases g i <;> simp
  rw [hmid_eq, hmid_eq] at hR hC
  -- Apply corner_bound at the 4 corners
  have hc00 := corner_bound (occ s (⟨0, by omega⟩, ⟨0, by omega⟩))
    (occ s (⟨0, by omega⟩, ⟨1, by omega⟩)) (occ s (⟨1, by omega⟩, ⟨0, by omega⟩))
    (occ s (⟨1, by omega⟩, ⟨1, by omega⟩))
  have hc01 := corner_bound (occ s (⟨0, by omega⟩, ⟨n - 1, by omega⟩))
    (occ s (⟨0, by omega⟩, ⟨n - 2, by omega⟩)) (occ s (⟨1, by omega⟩, ⟨n - 1, by omega⟩))
    (occ s (⟨1, by omega⟩, ⟨n - 2, by omega⟩))
  have hc10 := corner_bound (occ s (⟨n - 1, by omega⟩, ⟨0, by omega⟩))
    (occ s (⟨n - 2, by omega⟩, ⟨0, by omega⟩)) (occ s (⟨n - 1, by omega⟩, ⟨1, by omega⟩))
    (occ s (⟨n - 2, by omega⟩, ⟨1, by omega⟩))
  have hc11 := corner_bound (occ s (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩))
    (occ s (⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩)) (occ s (⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩))
    (occ s (⟨n - 2, by omega⟩, ⟨n - 2, by omega⟩))
  unfold emp at hR hC hM hA hTop hBot hLeft hRight
  unfold eqOcc at hR hC hM hA
  dsimp only at hR hC
  omega

-- ============================================================
-- Case n = 6: Exact 4-quadrant discharging certificate
-- ============================================================

private def wb3 (a b c : Bool) : ℤ :=
  match a, b, c with
  | false, false, false => 0
  | true,  false, false => -1
  | false, true,  false => 0
  | true,  true,  false => 1
  | false, false, true  => 1
  | true,  false, true  => 1
  | false, true,  true  => 2
  | true,  true,  true  => 3

private def wm3 (a b c : Bool) : ℤ :=
  match a, b, c with
  | false, false, false => 0
  | true,  false, false => -2
  | false, true,  false => -1
  | true,  true,  false => 0
  | false, false, true  => -1
  | true,  false, true  => -1
  | false, true,  true  => 0
  | true,  true,  true  => 0

private def wi3 (a b c : Bool) : ℤ :=
  match a, b, c with
  | false, false, false => 0
  | true,  false, false => -1
  | false, true,  false => 0
  | true,  true,  false => 0
  | false, false, true  => 1
  | true,  false, true  => 0
  | false, true,  true  => 0
  | true,  true,  true  => 0

private def wc2 (a b : Bool) : ℤ :=
  match a, b with
  | false, false => 0
  | true,  false => -1
  | false, true  => -1
  | true,  true  => 0

private def wd2 (a b : Bool) : ℤ :=
  match a, b with
  | false, false => 0
  | true,  false => -1
  | false, true  => 0
  | true,  true  => 1

private def ws1 (a : Bool) : ℤ :=
  if a then -1 else 0

private lemma line6_b3_le (f : Fin 6 → Bool) :
    (lineMoves 6 f : ℤ) + wb3 (f 0) (f 1) (f 2) + wb3 (f 5) (f 4) (f 3) ≤ 6 := by
  decide +revert

private lemma line6_m3_le (f : Fin 6 → Bool) :
    (lineMoves 6 f : ℤ) + wm3 (f 0) (f 1) (f 2) + wm3 (f 5) (f 4) (f 3) ≤ 4 := by
  decide +revert

private lemma line6_i3_le (f : Fin 6 → Bool) :
    (lineMoves 6 f : ℤ) + wi3 (f 0) (f 1) (f 2) + wi3 (f 5) (f 4) (f 3) ≤ 6 := by
  decide +revert

private lemma line5_d2_le (f : Fin 5 → Bool) :
    (lineMoves 5 f : ℤ) + wd2 (f 0) (f 1) + wd2 (f 4) (f 3) ≤ 4 := by
  decide +revert

private lemma line4_s1p2_le (f : Fin 4 → Bool) :
    (lineMoves 4 f : ℤ) + ws1 (f 0) + wc2 (f 1) (f 2) + ws1 (f 3) ≤ 2 := by
  decide +revert

private lemma line3_le (f : Fin 3 → Bool) :
    (lineMoves 3 f : ℤ) ≤ 2 := by
  decide +revert

private lemma line2_c2_le (f : Fin 2 → Bool) :
    (lineMoves 2 f : ℤ) + wc2 (f 0) (f 1) ≤ 0 := by
  decide +revert

private lemma quad3x3_le (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Bool) :
    -(wb3 a00 a01 a02 + wb3 a00 a10 a20 +
      wm3 a01 a11 a21 + wm3 a10 a11 a12 +
      wm3 a00 a11 a22 +
      wi3 a02 a12 a22 + wi3 a20 a21 a22 +
      wc2 a01 a10 +
      wd2 a01 a12 + wd2 a10 a21 +
      ws1 a02 + ws1 a20 +
      wc2 a12 a21) ≤ 6 := by
  cases a00 <;> cases a01 <;> cases a02 <;> decide +revert

lemma moves_le_six (s : Finset (Square 6)) : moves s ≤ 128 := by
  have h4 := moves_eq_four_dirs s
  have hR := rowMoves_eq_sum s
  have hC := colMoves_eq_sum s
  have hM := mainMoves_eq_sum s
  have hA : antiMoves s = mainMoves (flipH s) := antiMoves_eq_mainMoves_flipH s
  have hAM := mainMoves_eq_sum (flipH s)
  rw [Fin.sum_univ_six] at hR hC
  rw [Fin.sum_univ_six, Fin.sum_univ_five] at hM hAM
  -- 6 rows
  have hr0 := line6_b3_le (fun c => occ s (0, c))
  have hr1 := line6_m3_le (fun c => occ s (1, c))
  have hr2 := line6_i3_le (fun c => occ s (2, c))
  have hr3 := line6_i3_le (fun c => occ s (3, c))
  have hr4 := line6_m3_le (fun c => occ s (4, c))
  have hr5 := line6_b3_le (fun c => occ s (5, c))
  -- 6 cols
  have hc0 := line6_b3_le (fun r => occ s (r, 0))
  have hc1 := line6_m3_le (fun r => occ s (r, 1))
  have hc2 := line6_i3_le (fun r => occ s (r, 2))
  have hc3 := line6_i3_le (fun r => occ s (r, 3))
  have hc4 := line6_m3_le (fun r => occ s (r, 4))
  have hc5 := line6_b3_le (fun r => occ s (r, 5))
  -- Main diagonals
  have hmt0 := line6_m3_le (mainDiagTop s 0)
  have hmt1 := line5_d2_le (mainDiagTop s 1)
  have hmt2 := line4_s1p2_le (mainDiagTop s 2)
  have hmt3 := line3_le (mainDiagTop s 3)
  have hmt4 := line2_c2_le (mainDiagTop s 4)
  have hmt5 : lineMoves 1 (mainDiagTop s 5) = 0 := lineMoves_len1 1 rfl _
  have hmb0 := line5_d2_le (mainDiagBot s 0)
  have hmb1 := line4_s1p2_le (mainDiagBot s 1)
  have hmb2 := line3_le (mainDiagBot s 2)
  have hmb3 := line2_c2_le (mainDiagBot s 3)
  have hmb4 : lineMoves 1 (mainDiagBot s 4) = 0 := lineMoves_len1 1 rfl _
  -- Anti diagonals (via flipH s)
  have hat0 := line6_m3_le (mainDiagTop (flipH s) 0)
  have hat1 := line5_d2_le (mainDiagTop (flipH s) 1)
  have hat2 := line4_s1p2_le (mainDiagTop (flipH s) 2)
  have hat3 := line3_le (mainDiagTop (flipH s) 3)
  have hat4 := line2_c2_le (mainDiagTop (flipH s) 4)
  have hat5 : lineMoves 1 (mainDiagTop (flipH s) 5) = 0 := lineMoves_len1 1 rfl _
  have hab0 := line5_d2_le (mainDiagBot (flipH s) 0)
  have hab1 := line4_s1p2_le (mainDiagBot (flipH s) 1)
  have hab2 := line3_le (mainDiagBot (flipH s) 2)
  have hab3 := line2_c2_le (mainDiagBot (flipH s) 3)
  have hab4 : lineMoves 1 (mainDiagBot (flipH s) 4) = 0 := lineMoves_len1 1 rfl _
  -- 4 quadrants
  have hq0 := quad3x3_le
    (occ s (0, 0)) (occ s (0, 1)) (occ s (0, 2))
    (occ s (1, 0)) (occ s (1, 1)) (occ s (1, 2))
    (occ s (2, 0)) (occ s (2, 1)) (occ s (2, 2))
  have hq1 := quad3x3_le
    (occ s (0, 5)) (occ s (0, 4)) (occ s (0, 3))
    (occ s (1, 5)) (occ s (1, 4)) (occ s (1, 3))
    (occ s (2, 5)) (occ s (2, 4)) (occ s (2, 3))
  have hq2 := quad3x3_le
    (occ s (5, 0)) (occ s (5, 1)) (occ s (5, 2))
    (occ s (4, 0)) (occ s (4, 1)) (occ s (4, 2))
    (occ s (3, 0)) (occ s (3, 1)) (occ s (3, 2))
  have hq3 := quad3x3_le
    (occ s (5, 5)) (occ s (5, 4)) (occ s (5, 3))
    (occ s (4, 5)) (occ s (4, 4)) (occ s (4, 3))
    (occ s (3, 5)) (occ s (3, 4)) (occ s (3, 3))
  -- Simplify mainDiagTop / mainDiagBot / flipH applications
  have hfin : ∀ (a : ℕ) (h : a < 6), (⟨a, h⟩ : Fin 6) =
      match a with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | _ => 5 := by
    intro a h
    interval_cases a <;> rfl
  norm_num [mainDiagTop, mainDiagBot, occ_flipH, Fin.rev] at hM hAM hmt0 hmt1 hmt2 hmt3 hmt4 hmb0 hmb1 hmb2 hmb3 hat0 hat1 hat2 hat3 hat4 hab0 hab1 hab2 hab3
  simp only [hfin] at hmt0 hmt1 hmt2 hmt3 hmt4 hmb0 hmb1 hmb2 hmb3 hat0 hat1 hat2 hat3 hat4 hab0 hab1 hab2 hab3
  -- Notice wc2 is symmetric!
  have hwc2_sym : ∀ a b, wc2 a b = wc2 b a := by decide
  -- Match symmetric wc2 terms if needed
  have hsym1 := hwc2_sym (occ s (1, 0)) (occ s (0, 1))
  have hsym2 := hwc2_sym (occ s (1, 5)) (occ s (0, 4))
  have hsym3 := hwc2_sym (occ s (4, 0)) (occ s (5, 1))
  have hsym4 := hwc2_sym (occ s (4, 5)) (occ s (5, 4))
  have hsym5 := hwc2_sym (occ s (1, 2)) (occ s (2, 1))
  have hsym6 := hwc2_sym (occ s (1, 3)) (occ s (2, 4))
  have hsym7 := hwc2_sym (occ s (4, 2)) (occ s (3, 1))
  have hsym8 := hwc2_sym (occ s (4, 3)) (occ s (3, 4))
  have hM' : mainMoves s =
      lineMoves 6 (mainDiagTop s 0) + lineMoves 5 (mainDiagTop s 1) +
      lineMoves 4 (mainDiagTop s 2) + lineMoves 3 (mainDiagTop s 3) +
      lineMoves 2 (mainDiagTop s 4) + lineMoves 1 (mainDiagTop s 5) +
      (lineMoves 5 (mainDiagBot s 0) + lineMoves 4 (mainDiagBot s 1) +
       lineMoves 3 (mainDiagBot s 2) + lineMoves 2 (mainDiagBot s 3) +
       lineMoves 1 (mainDiagBot s 4)) := hM
  have hAM' : mainMoves (flipH s) =
      lineMoves 6 (mainDiagTop (flipH s) 0) + lineMoves 5 (mainDiagTop (flipH s) 1) +
      lineMoves 4 (mainDiagTop (flipH s) 2) + lineMoves 3 (mainDiagTop (flipH s) 3) +
      lineMoves 2 (mainDiagTop (flipH s) 4) + lineMoves 1 (mainDiagTop (flipH s) 5) +
      (lineMoves 5 (mainDiagBot (flipH s) 0) + lineMoves 4 (mainDiagBot (flipH s) 1) +
       lineMoves 3 (mainDiagBot (flipH s) 2) + lineMoves 2 (mainDiagBot (flipH s) 3) +
       lineMoves 1 (mainDiagBot (flipH s) 4)) := hAM
  clear hM hAM
  zify at h4 hR hC hM' hA hAM' hmt3 hmb2 hat3 hab2 hmt5 hmb4 hat5 hab4 ⊢
  linarith

end A275815Work


theorem OMA.solution : OMA.R_oeis_a275815_R1.H2 := by
  intro n hn m hm
  rcases hm with ⟨s, rfl⟩
  by_cases h7 : 7 ≤ n
  · exact A275815Work.moves_le_ge_seven h7 s
  · have h6 : n = 6 := by omega
    subst h6
    exact A275815Work.moves_le_six s
