import OMAReductions.R_mo_306499_R1

-- Step mo-306499.R1.H2: hypothesis H2 of reduction mo-306499.R1

private lemma prod_divisors_sq (g : ℕ) (hg : 0 < g) :
    (∏ d ∈ g.divisors, d) ^ 2 = g ^ g.divisors.card := by
  have h1 : (∏ d ∈ g.divisors, d) = ∏ d ∈ g.divisors, (g / d) := by
    refine Finset.prod_bij (fun d _ => g / d) ?_ ?_ ?_ ?_
    · intro d hd
      rw [Nat.mem_divisors] at hd ⊢
      exact ⟨Nat.div_dvd_of_dvd hd.1, hd.2⟩
    · intro d1 hd1 d2 hd2 h
      rw [Nat.mem_divisors] at hd1 hd2
      have h1 := Nat.div_mul_cancel hd1.1
      have h2 := Nat.div_mul_cancel hd2.1
      have hd1_pos : 0 < g / d1 := Nat.div_pos (Nat.le_of_dvd hg hd1.1) (Nat.pos_of_dvd_of_pos hd1.1 hg)
      nlinarith
    · intro d hd
      rw [Nat.mem_divisors] at hd
      refine ⟨g / d, ?_, Nat.div_div_self hd.1 (by omega)⟩
      rw [Nat.mem_divisors]
      exact ⟨Nat.div_dvd_of_dvd hd.1, hd.2⟩
    · intro d hd
      exact (Nat.div_div_self (Nat.mem_divisors.mp hd).1 (by omega)).symm
  calc
    (∏ d ∈ g.divisors, d) ^ 2
        = (∏ d ∈ g.divisors, d) * (∏ d ∈ g.divisors, (g / d)) := by rw [sq, ← h1]
    _ = ∏ d ∈ g.divisors, (d * (g / d)) := by rw [← Finset.prod_mul_distrib]
    _ = ∏ d ∈ g.divisors, g := by
        refine Finset.prod_congr rfl fun d hd => ?_
        rw [Nat.mem_divisors] at hd
        exact Nat.mul_div_cancel' hd.1
    _ = g ^ g.divisors.card := by rw [Finset.prod_const]

private lemma mul_succ_lt_two_mul_two_pow (e : ℕ) : e * (e + 1) < 2 * 2 ^ e := by
  induction e with
  | zero => decide
  | succ n ih =>
    cases n with
    | zero => decide
    | succ m =>
      have hle : m + 2 ≤ 2 ^ (m + 1) := by
        clear ih
        induction m with
        | zero => decide
        | succ k ihk =>
          rw [pow_succ]
          omega
      rw [pow_succ]
      nlinarith

private lemma prod_divisors_not_pow (g : ℕ) (hg : 2 ≤ g) (m : ℕ) :
    (∏ d ∈ g.divisors, d) ≠ m ^ g := by
  intro h
  have hg0 : g ≠ 0 := by omega
  have hsq : m ^ (2 * g) = g ^ g.divisors.card := by
    have := prod_divisors_sq g (by omega)
    rw [h, ← pow_mul, mul_comm] at this
    exact this
  let p := g.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpg : p ∣ g := Nat.minFac_dvd g
  have hfac := congrArg (fun n => n.factorization p) hsq
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hfac
  let e := g.factorization p
  have he : 1 ≤ e := (hp.dvd_iff_one_le_factorization hg0).mp hpg
  have hcard_pos : 0 < g.divisors.card := Finset.card_pos.mpr ⟨g, Nat.mem_divisors.mpr ⟨dvd_refl g, hg0⟩⟩
  have hm_pos : 1 ≤ m.factorization p := by
    by_contra hm0
    have hm0' : m.factorization p = 0 := by omega
    rw [hm0', mul_zero] at hfac
    have : 0 < g.divisors.card * g.factorization p := Nat.mul_pos hcard_pos he
    omega
  have hineq : 2 * g ≤ g.divisors.card * e := by
    calc 2 * g = 2 * g * 1 := (mul_one _).symm
      _ ≤ 2 * g * m.factorization p := Nat.mul_le_mul_left _ hm_pos
      _ = g.divisors.card * e := hfac
  let r := g / p ^ e
  have hpe_dvd : p ^ e ∣ g := Nat.ordProj_dvd g p
  have hg_eq : p ^ e * r = g := Nat.mul_div_cancel' hpe_dvd
  have hcop : Nat.Coprime (p ^ e) r := Nat.coprime_ordCompl hp hg0 |>.pow_left e
  have hr_pos : 0 < r := Nat.div_pos (Nat.le_of_dvd (by omega) hpe_dvd) (pow_pos hp.pos e)
  have hcard_mul : g.divisors.card ≤ (p ^ e).divisors.card * r.divisors.card := by
    rw [← hg_eq, Nat.divisors_mul]
    exact Finset.card_mul_le
  have hcard_pe : (p ^ e).divisors.card = e + 1 := by
    rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
  have hcard_r : r.divisors.card ≤ r := by
    have hsub : r.divisors ⊆ Finset.Icc 1 r := by
      intro d hd
      rw [Nat.mem_divisors] at hd
      rw [Finset.mem_Icc]
      exact ⟨Nat.pos_of_dvd_of_pos hd.1 hr_pos, Nat.le_of_dvd hr_pos hd.1⟩
    calc r.divisors.card ≤ (Finset.Icc 1 r).card := Finset.card_le_card hsub
      _ = r := by simp
  have hbound : 2 * p ^ e * r ≤ (e + 1) * r * e := by
    calc 2 * p ^ e * r = 2 * g := by rw [← hg_eq]; ring
      _ ≤ g.divisors.card * e := hineq
      _ ≤ (p ^ e).divisors.card * r.divisors.card * e := by gcongr
      _ = (e + 1) * r.divisors.card * e := by rw [hcard_pe]
      _ ≤ (e + 1) * r * e := by gcongr
  have hbound2 : 2 * p ^ e ≤ e * (e + 1) := by
    have : 2 * p ^ e * r ≤ e * (e + 1) * r := by linarith
    exact Nat.le_of_mul_le_mul_right this hr_pos
  have hp2 : 2 ≤ p := hp.two_le
  have hpow2 : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp2 e
  have hlt := mul_succ_lt_two_mul_two_pow e
  omega

private lemma f_pow_eq_of_gt {f : ℕ → ℕ}
    (hf : ∀ a g : ℕ, (∀ b k : ℕ, b ^ k = a → k = 1) →
      f (a ^ g) = ∏ x ∈ g.divisors ∪ g.properDivisors.image (fun e => a ^ e), x)
    {a g : ℕ} (ha : ∀ b k : ℕ, b ^ k = a → k = 1) (hg : 2 ≤ g) (hag : g < a) :
    f (a ^ g) = (∏ d ∈ g.divisors, d) * a ^ (∑ e ∈ g.properDivisors, e) := by
  rw [hf a g ha]
  have hdisj : Disjoint g.divisors (g.properDivisors.image (fun e => a ^ e)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Nat.mem_divisors] at hx1
    rw [Finset.mem_image] at hx2
    rcases hx2 with ⟨e, he, rfl⟩
    rw [Nat.mem_properDivisors] at he
    have he1 : 1 ≤ e := Nat.pos_of_dvd_of_pos he.1 (by omega)
    have hle1 : a ^ e ≤ g := Nat.le_of_dvd (by omega) hx1.1
    have hle2 : a ≤ a ^ e := Nat.le_self_pow (by omega) a
    omega
  rw [Finset.prod_union hdisj]
  congr 1
  have hinj : Set.InjOn (fun e : ℕ => a ^ e) (g.properDivisors : Set ℕ) := by
    intro e1 _ e2 _ h
    exact Nat.pow_right_injective (by omega : 1 < a) h
  rw [Finset.prod_image hinj, Finset.prod_pow_eq_pow_sum]

private lemma no_div_inf_pow {g s x0 : ℕ} (hg : 0 < g) (hnd : ¬ g ∣ s) (hx0 : 0 < x0)
    (h : ∀ k, g ^ k ∣ s ^ k * x0) : False := by
  let c := Nat.gcd g s
  have hc : 0 < c := Nat.gcd_pos_of_pos_left s hg
  let g' := g / c
  let s' := s / c
  have hg_eq : c * g' = g := Nat.mul_div_cancel' (Nat.gcd_dvd_left g s)
  have hs_eq : c * s' = s := Nat.mul_div_cancel' (Nat.gcd_dvd_right g s)
  have hcop : Nat.Coprime g' s' := Nat.coprime_div_gcd_div_gcd hc
  have hg'_ge : 2 ≤ g' := by
    by_contra hlt
    have h01 : g' = 0 ∨ g' = 1 := by
      have : g' < 2 := Nat.lt_of_not_ge hlt
      exact Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp this)
    rcases h01 with h0 | h1
    · rw [h0, mul_zero] at hg_eq; omega
    · rw [h1, mul_one] at hg_eq
      exact hnd (hg_eq ▸ Nat.gcd_dvd_right g s)
  have hdvd : ∀ k, g' ^ k ∣ x0 := by
    intro k
    have hk := h k
    rw [← hg_eq, ← hs_eq, mul_pow, mul_pow, mul_assoc] at hk
    have hk' : g' ^ k ∣ s' ^ k * x0 := Nat.dvd_of_mul_dvd_mul_left (pow_pos hc k) hk
    exact (hcop.pow k k).dvd_of_dvd_mul_left hk'
  have hle : g' ^ x0 ≤ x0 := Nat.le_of_dvd hx0 (hdvd x0)
  have hlt : x0 < 2 ^ x0 := Nat.lt_two_pow_self
  have hpow : 2 ^ x0 ≤ g' ^ x0 := Nat.pow_le_pow_left hg'_ge x0
  omega

theorem OMA.solution : OMA.R_mo_306499_R1.H2 := by
  intro f hf n _ hK
  rcases hK with ⟨K, g, hKg⟩
  by_cases hg0 : g = 0
  · subst hg0
    obtain ⟨a1, _, ha1⟩ := hKg K (le_refl K)
    obtain ⟨a2, _, ha2⟩ := hKg (K + 1) (by omega)
    refine ⟨K, 1, by omega, ?_⟩
    rw [ha1, ha2, pow_zero, pow_zero]
  by_cases hg1 : g = 1
  · subst hg1
    obtain ⟨a1, ha1_np, ha1⟩ := hKg K (le_refl K)
    obtain ⟨a2, ha2_np, ha2⟩ := hKg (K + 1) (by omega)
    have hstep : f^[K + 1] n = f (f^[K] n) := Function.iterate_succ_apply' f K n
    rw [ha1, ha2, pow_one, pow_one] at hstep
    have hf1 := hf a1 1 ha1_np
    simp only [pow_one, Nat.divisors_one, Nat.properDivisors_one, Finset.image_empty,
      Finset.union_empty, Finset.prod_singleton] at hf1
    rw [hf1] at hstep
    have := ha2_np 1 2 (by simp [hstep])
    omega
  have hg2 : 2 ≤ g := by omega
  by_contra hno
  push Not at hno
  have hinj_f : Function.Injective (fun k => f^[k] n) := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exfalso
      have := hno i (j - i) (by omega)
      rw [Nat.add_sub_cancel' (le_of_lt hlt)] at this
      exact this hij.symm
    · rfl
    · exfalso
      have := hno j (i - j) (by omega)
      rw [Nat.add_sub_cancel' (le_of_lt hgt)] at this
      exact this hij
  choose a ha_np ha_eq using fun j => hKg (K + j) (by omega)
  have hinj_a : Function.Injective a := by
    intro i j hij
    have : f^[K + i] n = f^[K + j] n := by rw [ha_eq i, ha_eq j, hij]
    have := hinj_f this
    omega
  have hfin : {j : ℕ | a j ≤ g}.Finite := by
    have hsub : {j : ℕ | a j ≤ g} ⊆ a ⁻¹' (Set.Iic g) := fun j hj => hj
    exact ((Set.finite_Iic g).preimage hinj_a.injOn).subset hsub
  obtain ⟨M0, hM0⟩ : ∃ M0 : ℕ, ∀ j, M0 ≤ j → g < a j := by
    by_cases hne : {j : ℕ | a j ≤ g}.Nonempty
    · refine ⟨hfin.toFinset.max' (hfin.toFinset_nonempty.mpr hne) + 1, fun j hj => ?_⟩
      by_contra hle
      push Not at hle
      have hmem : j ∈ hfin.toFinset := hfin.mem_toFinset.mpr hle
      have := Finset.le_max' hfin.toFinset j hmem
      omega
    · refine ⟨0, fun j _ => ?_⟩
      by_contra hle
      push Not at hle
      exact hne ⟨j, hle⟩
  let D := ∏ d ∈ g.divisors, d
  let s := ∑ e ∈ g.properDivisors, e
  have hrec : ∀ j, M0 ≤ j → (a (j + 1)) ^ g = D * (a j) ^ s := by
    intro j hj
    have hstep : f^[K + (j + 1)] n = f (f^[K + j] n) := by
      rw [show K + (j + 1) = (K + j) + 1 by omega, Function.iterate_succ_apply']
    rw [ha_eq (j + 1), ha_eq j] at hstep
    rw [hstep, f_pow_eq_of_gt hf (ha_np j) hg2 (hM0 j hj)]
  by_cases hsg : s < g
  · let B := max (a M0) D
    have hbound : ∀ t, a (M0 + t) ≤ B := by
      intro t
      induction t with
      | zero => exact le_max_left _ _
      | succ t iht =>
        have hstep := hrec (M0 + t) (by omega)
        have h1 : (a (M0 + (t + 1))) ^ g ≤ B ^ g := by
          calc (a (M0 + (t + 1))) ^ g
              = D * (a (M0 + t)) ^ s := by rw [← Nat.add_assoc]; exact hstep
            _ ≤ B * B ^ (g - 1) := by
                have hD : D ≤ B := le_max_right _ _
                have ha_pos : 1 ≤ B := le_trans (by have := hM0 M0 (le_refl M0); omega) (le_max_left _ _)
                have hpow : (a (M0 + t)) ^ s ≤ B ^ (g - 1) :=
                  le_trans (Nat.pow_le_pow_left iht s) (Nat.pow_le_pow_right ha_pos (by omega))
                exact Nat.mul_le_mul hD hpow
            _ = B ^ g := by
                conv_rhs => rw [show g = (g - 1) + 1 by omega, pow_succ, mul_comm]
        exact le_of_pow_le_pow_left₀ (by omega : g ≠ 0) (Nat.zero_le B) h1
    have hcard := Fintype.card_le_of_injective
      (fun t : Fin (B + 2) => (⟨a (M0 + t.1), Nat.lt_succ_of_le (hbound t.1)⟩ : Fin (B + 1)))
      (fun t1 t2 h => by
        have h' : a (M0 + t1.1) = a (M0 + t2.1) := congrArg Fin.val h
        have := hinj_a h'
        exact Fin.ext (by omega))
    simp at hcard
  · by_cases hdvd : g ∣ s
    · rcases hdvd with ⟨q, hq⟩
      have hstep := hrec M0 (le_refl M0)
      rw [hq, mul_comm g q, pow_mul] at hstep
      have haM0_pos : 0 < (a M0) ^ q := pow_pos (by have := hM0 M0 (le_refl M0); omega) q
      have hdvd_pow : ((a M0) ^ q) ^ g ∣ (a (M0 + 1)) ^ g := ⟨D, by rw [hstep, mul_comm]⟩
      have hdvd_base : (a M0) ^ q ∣ a (M0 + 1) := (Nat.pow_dvd_pow_iff (by omega : g ≠ 0)).mp hdvd_pow
      rcases hdvd_base with ⟨m, hm⟩
      rw [hm, mul_pow, mul_comm] at hstep
      have hD : D = m ^ g := Nat.eq_of_mul_eq_mul_right (pow_pos haM0_pos g) hstep.symm
      exact prod_divisors_not_pow g hg2 m hD
    · have hs_gt : g < s := by
        have : s ≠ g := fun h => hdvd (h ▸ dvd_refl g)
        omega
      let p := g.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpg : p ∣ g := Nat.minFac_dvd g
      have hD_pos : 0 < D := Finset.prod_pos fun d hd =>
        Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (by omega)
      have hpD : p ∣ D := dvd_trans hpg (Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨dvd_refl g, by omega⟩))
      let d := D.factorization p
      have hd_pos : 0 < d := (hp.dvd_iff_one_le_factorization (by omega)).mp hpD
      let v : ℕ → ℕ := fun k => (a (M0 + k)).factorization p
      have hv_rec : ∀ k, g * v (k + 1) = d + s * v k := by
        intro k
        have hstep := hrec (M0 + k) (by omega)
        have ha_pos : a (M0 + k) ≠ 0 := by have := hM0 (M0 + k) (by omega); omega
        have hfac := congrArg (fun x => x.factorization p) hstep
        rw [Nat.factorization_pow, Nat.factorization_mul (by omega) (pow_ne_zero s ha_pos),
          Nat.factorization_pow] at hfac
        simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.add_apply] at hfac
        simpa [v, d, Nat.add_assoc] using hfac
      let x : ℕ → ℕ := fun k => (s - g) * v k + d
      have hx_rec : ∀ k, g * x (k + 1) = s * x k := by
        intro k
        have hk := hv_rec k
        dsimp only [x]
        zify [le_of_lt hs_gt] at hk ⊢
        nlinarith
      have hx_pow : ∀ k, g ^ k * x k = s ^ k * x 0 := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk =>
          calc g ^ (k + 1) * x (k + 1)
              = g ^ k * (g * x (k + 1)) := by ring
            _ = g ^ k * (s * x k) := by rw [hx_rec k]
            _ = s * (g ^ k * x k) := by ring
            _ = s * (s ^ k * x 0) := by rw [ihk]
            _ = s ^ (k + 1) * x 0 := by ring
      exact no_div_inf_pow (by omega) hdvd (by dsimp [x]; omega)
        (fun k => ⟨x k, (hx_pow k).symm⟩)
