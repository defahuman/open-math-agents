import OMAReductions.R_OeisA38107_conjecture_R2

-- Step OeisA38107.conjecture.R2.H1: hypothesis H1 of reduction OeisA38107.conjecture.R2
-- Credit: @defahuman

namespace OMA.P_OeisA38107_R2_H1

open OeisA38107 Real Chebyshev
open scoped BigOperators

/-! ### Part 1: Fast kernel verification of `a i` for `i ≤ 74` -/

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73]

private def divFree (m : ℕ) : List ℕ → Bool
  | [] => true
  | p :: ps => if m ≤ p then true else if m % p == 0 then false else divFree m ps

private def isPrimeFast (m : ℕ) : Bool :=
  decide (2 ≤ m) && divFree m smallPrimes

private lemma smallPrimes_prime : ∀ p ∈ smallPrimes, Nat.Prime p := by
  decide

private lemma mem_smallPrimes_of_prime {p : ℕ} (hp : p.Prime) (hlt : p < 74) :
    p ∈ smallPrimes := by
  have h : ∀ q < 74, Nat.Prime q → q ∈ smallPrimes := by decide
  exact h p hlt hp

private lemma divFree_eq_true_iff (m : ℕ) (L : List ℕ) (hL : L.Pairwise (· < ·)) :
    divFree m L = true ↔ ∀ p ∈ L, p < m → m % p ≠ 0 := by
  induction L with
  | nil => simp [divFree]
  | cons p ps ih =>
    have hps : ps.Pairwise (· < ·) := (List.pairwise_cons.mp hL).2
    have hgt : ∀ q ∈ ps, p < q := (List.pairwise_cons.mp hL).1
    simp only [divFree, List.mem_cons, forall_eq_or_imp]
    by_cases hmp : m ≤ p
    · simp only [hmp, ↓reduceIte, true_iff]
      refine ⟨fun h => by omega, fun q hq hqm => ?_⟩
      have := hgt q hq
      omega
    · simp only [hmp, ↓reduceIte]
      by_cases hmod : m % p = 0
      · simp [hmod, show p < m by omega]
      · simp only [beq_iff_eq, hmod, ↓reduceIte, ih hps]
        exact ⟨fun h => ⟨fun _ => hmod, h⟩, fun h => h.2⟩

private lemma isPrimeFast_iff {m : ℕ} (hm : m < 5476) :
    isPrimeFast m = true ↔ m.Prime := by
  have hpw : smallPrimes.Pairwise (· < ·) := by decide
  rw [isPrimeFast, Bool.and_eq_true, decide_eq_true_eq, divFree_eq_true_iff m smallPrimes hpw]
  constructor
  · rintro ⟨hm2, hdiv⟩
    by_contra hnp
    have hmin_prime : m.minFac.Prime := Nat.minFac_prime (by omega)
    have hmin_sq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
    have hmin_lt74 : m.minFac < 74 := by nlinarith
    have hmin_lt : m.minFac < m := by
      have hle : m.minFac ≤ m := Nat.minFac_le (by omega)
      rcases eq_or_lt_of_le hle with heq | hlt
      · exact False.elim (hnp (heq ▸ hmin_prime))
      · exact hlt
    have hmem : m.minFac ∈ smallPrimes := mem_smallPrimes_of_prime hmin_prime hmin_lt74
    exact hdiv m.minFac hmem hmin_lt (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd m))
  · intro hp
    refine ⟨hp.two_le, fun q hq hqm hmod => ?_⟩
    have hqp : q.Prime := smallPrimes_prime q hq
    have hdvd : q ∣ m := Nat.dvd_of_mod_eq_zero hmod
    rcases (Nat.dvd_prime hp).mp hdvd with rfl | rfl
    · exact hqp.ne_one rfl
    · omega

private def countPrimesFast : ℕ → ℕ
  | 0 => 0
  | m + 1 => countPrimesFast m + if isPrimeFast m then 1 else 0

private lemma countPrimesFast_eq {m : ℕ} (hm : m ≤ 5476) :
    countPrimesFast m = (Nat.primesBelow m).card := by
  induction m with
  | zero => simp [countPrimesFast]
  | succ m ih =>
    rw [countPrimesFast, ih (by omega)]
    have hcard : (Nat.primesBelow (m + 1)).card =
        (Nat.primesBelow m).card + if m.Prime then 1 else 0 := by
      rw [Nat.primesBelow, Finset.range_add_one, Finset.filter_insert]
      split_ifs with hp
      · rw [Finset.card_insert_of_notMem]
        · rfl
        · simp [Finset.mem_filter]
      · simp [Nat.primesBelow]
    rw [hcard]
    have hiff : isPrimeFast m = true ↔ m.Prime := isPrimeFast_iff (by omega)
    by_cases hp : m.Prime
    · simp [hp, hiff.mpr hp]
    · have hf : isPrimeFast m = false := Bool.eq_false_iff.mpr (fun h => hp (hiff.mp h))
      simp [hp, hf]

private def aList : List ℕ :=
  [0, 0, 2, 4, 6, 9, 11, 15, 18, 22, 25, 30, 34, 39, 44, 48, 54, 61, 66, 72, 78, 85, 92, 99,
   105, 114, 122, 129, 137, 146, 154, 162, 172, 181, 191, 200, 210, 219, 228, 240, 251, 263,
   274, 283, 295, 306, 319, 329, 342, 357, 367, 378, 393, 409, 421, 434, 445, 457, 474, 487,
   503, 519, 532, 549, 564, 578, 594, 609, 624, 641, 654, 675, 690, 705, 722]

private def countRange : ℕ → ℕ → ℕ → ℕ
  | 0, lo, hi => if lo < hi then (if isPrimeFast lo then 1 else 0) else 0
  | d + 1, lo, hi =>
    if hi ≤ lo then 0
    else if hi ≤ lo + 1 then (if isPrimeFast lo then 1 else 0)
    else
      let mid := (lo + hi) / 2
      countRange d lo mid + countRange d mid hi

private lemma countRange_eq : ∀ d lo hi, hi - lo ≤ 2 ^ d → lo ≤ hi →
    countRange d lo hi + countPrimesFast lo = countPrimesFast hi
  | 0, lo, hi, hlen, hle => by
    simp only [countRange, Nat.pow_zero] at hlen ⊢
    by_cases hlt : lo < hi
    · have hhi : hi = lo + 1 := by omega
      subst hhi
      simp only [hlt, ↓reduceIte]
      cases hp : isPrimeFast lo <;> simp [countPrimesFast, hp, Nat.add_comm]
    · have hhi : hi = lo := by omega
      subst hhi
      simp
  | d + 1, lo, hi, hlen, hle => by
    simp only [countRange]
    by_cases h1 : hi ≤ lo
    · have hhi : hi = lo := by omega
      subst hhi
      simp
    · by_cases h2 : hi ≤ lo + 1
      · have hhi : hi = lo + 1 := by omega
        subst hhi
        simp only [h1, h2, ↓reduceIte]
        cases hp : isPrimeFast lo <;> simp [countPrimesFast, hp, Nat.add_comm]
      · simp only [h1, h2, ↓reduceIte]
        set mid := (lo + hi) / 2
        have hlo_mid : lo ≤ mid := by omega
        have hmid_hi : mid ≤ hi := by omega
        have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
        have hlen1 : mid - lo ≤ 2 ^ d := by omega
        have hlen2 : hi - mid ≤ 2 ^ d := by omega
        have ih1 := countRange_eq d lo mid hlen1 hlo_mid
        have ih2 := countRange_eq d mid hi hlen2 hmid_hi
        omega

private def checkTableAux : ℕ → ℕ → ℕ → List ℕ → Bool
  | _, _, _, [] => true
  | i, prev, c, v :: vs =>
    let c' := c + countRange 8 prev (i * i)
    (c' == v) && checkTableAux (i + 1) (i * i) c' vs

private lemma checkTableAux_sound :
    ∀ vs i prev c,
      checkTableAux i prev c vs = true →
      c = countPrimesFast prev →
      prev ≤ i * i →
      i * i - prev ≤ 256 →
      i + vs.length ≤ 75 →
      ∀ k (hk : k < vs.length), countPrimesFast ((i + k) * (i + k)) = vs[k]
  | [], _, _, _, _, _, _, _, _, k, hk => by simp at hk
  | v :: vs, i, prev, c, h, hc, hle, hdiff, hlen, k, hk => by
    simp only [checkTableAux, Bool.and_eq_true, beq_iff_eq] at h
    have hc' : c + countRange 8 prev (i * i) = countPrimesFast (i * i) := by
      have hr := countRange_eq 8 prev (i * i) (by norm_num; omega) hle
      omega
    rcases k with _ | k
    · simpa [hc'] using h.1
    · have hk' : k < vs.length := by simpa using hk
      have hlen' : i + 1 + vs.length ≤ 75 := by simp only [List.length_cons] at hlen; omega
      have hle' : i * i ≤ (i + 1) * (i + 1) := by nlinarith
      have hdiff' : (i + 1) * (i + 1) - i * i ≤ 256 := by
        have hsq : (i + 1) * (i + 1) = i * i + 2 * i + 1 := by ring
        omega
      have hrec := checkTableAux_sound vs (i + 1) (i * i) (c + countRange 8 prev (i * i))
        h.2 hc' hle' hdiff' hlen' k hk'
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using hrec

private lemma checkTable_ok : checkTableAux 0 0 0 aList = true := by
  decide

private lemma a_eq_aList {i : ℕ} (hi : i ≤ 74) : a i = aList.getD i 0 := by
  have hlen : aList.length = 75 := by decide
  have hi' : i < aList.length := by omega
  have hsq : i * i ≤ 5476 := by nlinarith
  have h1 := checkTableAux_sound aList 0 0 0 checkTable_ok rfl (by omega) (by omega) (by omega) i hi'
  simp only [zero_add] at h1
  rw [a, sq, ← countPrimesFast_eq hsq, h1]
  simp [List.getD_eq_getElem?_getD, hi']

private lemma aList_pos {i : ℕ} (hi2 : 2 ≤ i) (hi74 : i ≤ 74) : 0 < aList.getD i 0 := by
  have h : ∀ j ∈ Finset.Icc 2 74, 0 < aList.getD j 0 := by decide
  exact h i (Finset.mem_Icc.mpr ⟨hi2, hi74⟩)

private lemma sum_inv_le_of_nat_bound {l r B : ℕ} (hl : 2 ≤ l) (hr : r ≤ 74)
    (hB : ∑ i ∈ Finset.Icc l r, (10000000 / aList.getD i 0 + 1) ≤ B) :
    (∑ i ∈ Finset.Icc l r, (1 : ℝ) / a i) ≤ (B : ℝ) / 10000000 := by
  have hstep : ∀ i ∈ Finset.Icc l r,
      (1 : ℝ) / a i ≤ ((10000000 / aList.getD i 0 + 1 : ℕ) : ℝ) / 10000000 := by
    intro i hi
    have hi' := Finset.mem_Icc.mp hi
    rw [a_eq_aList (by omega)]
    set v := aList.getD i 0
    have hv : 0 < v := aList_pos (by omega) (by omega)
    have hnat : 10000000 ≤ v * (10000000 / v + 1) := by
      have := Nat.lt_div_mul_add hv (a := 10000000)
      nlinarith
    have hvR : (0 : ℝ) < v := by exact_mod_cast hv
    rw [div_le_div_iff₀ hvR (by positivity : (0 : ℝ) < 10000000), one_mul]
    have : (10000000 : ℝ) ≤ (v : ℝ) * ((10000000 / v + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  calc (∑ i ∈ Finset.Icc l r, (1 : ℝ) / a i)
      ≤ ∑ i ∈ Finset.Icc l r, ((10000000 / aList.getD i 0 + 1 : ℕ) : ℝ) / 10000000 :=
        Finset.sum_le_sum hstep
    _ = ((∑ i ∈ Finset.Icc l r, (10000000 / aList.getD i 0 + 1) : ℕ) : ℝ) / 10000000 := by
        rw [← Finset.sum_div]; push_cast; rfl
    _ ≤ (B : ℝ) / 10000000 := by
        gcongr

private lemma sum_inv_ge_of_nat_bound {l r B : ℕ} (hl : 2 ≤ l) (hr : r ≤ 74)
    (hB : B ≤ ∑ i ∈ Finset.Icc l r, (10000000 / aList.getD i 0)) :
    (B : ℝ) / 10000000 ≤ ∑ i ∈ Finset.Icc l r, (1 : ℝ) / a i := by
  have hstep : ∀ i ∈ Finset.Icc l r,
      ((10000000 / aList.getD i 0 : ℕ) : ℝ) / 10000000 ≤ (1 : ℝ) / a i := by
    intro i hi
    have hi' := Finset.mem_Icc.mp hi
    rw [a_eq_aList (by omega)]
    set v := aList.getD i 0
    have hv : 0 < v := aList_pos (by omega) (by omega)
    have hnat : v * (10000000 / v) ≤ 10000000 := Nat.mul_div_le 10000000 v
    have hvR : (0 : ℝ) < v := by exact_mod_cast hv
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 10000000) hvR, one_mul]
    have : (v : ℝ) * ((10000000 / v : ℕ) : ℝ) ≤ 10000000 := by exact_mod_cast hnat
    linarith
  calc (B : ℝ) / 10000000
      ≤ ((∑ i ∈ Finset.Icc l r, (10000000 / aList.getD i 0) : ℕ) : ℝ) / 10000000 := by
        gcongr
    _ = ∑ i ∈ Finset.Icc l r, ((10000000 / aList.getD i 0 : ℕ) : ℝ) / 10000000 := by
        rw [← Finset.sum_div]; push_cast; rfl
    _ ≤ ∑ i ∈ Finset.Icc l r, (1 : ℝ) / a i := Finset.sum_le_sum hstep

private lemma finite_sum_3_17 : (∑ i ∈ Finset.Icc 3 17, (1 : ℝ) / a i) ≤ 1 := by
  have h := sum_inv_le_of_nat_bound (l := 3) (r := 17) (B := 10000000) (by omega) (by omega) (by decide)
  linarith

private lemma finite_sum_3_18 : 1 + 1 / 3000 ≤ ∑ i ∈ Finset.Icc 3 18, (1 : ℝ) / a i := by
  have h := sum_inv_ge_of_nat_bound (l := 3) (r := 18) (B := 10004000) (by omega) (by omega) (by decide)
  linarith

private lemma finite_sum_4_73 : (∑ i ∈ Finset.Icc 4 73, (1 : ℝ) / a i) ≤ 1 := by
  have h := sum_inv_le_of_nat_bound (l := 4) (r := 73) (B := 10000000) (by omega) (by omega) (by decide)
  linarith

private lemma finite_sum_4_74 : 1 + 1 / 3000 ≤ ∑ i ∈ Finset.Icc 4 74, (1 : ℝ) / a i := by
  have h := sum_inv_ge_of_nat_bound (l := 4) (r := 74) (B := 10003600) (by omega) (by omega) (by decide)
  linarith

private lemma finite_sum_5_74 : (∑ i ∈ Finset.Icc 5 74, (1 : ℝ) / a i) ≤ 834 / 1000 := by
  have h := sum_inv_le_of_nat_bound (l := 5) (r := 74) (B := 8340000) (by omega) (by omega) (by decide)
  linarith

/-! ### Part 2: Chebyshev 30-identity `T n ∣ lcmUpto (30 * n)` and `C ^ n ≤ 15 * n * T n` -/

private lemma floor30_bounds (a d : ℕ) :
    (15 * a) / d + (10 * a) / d + (6 * a) / d ≤ (30 * a) / d + a / d ∧
    (30 * a) / d + a / d ≤ (15 * a) / d + (10 * a) / d + (6 * a) / d + 1 := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  have hdpos : 0 < d := Nat.pos_of_ne_zero hd
  set q := a / d
  set r := a % d
  have ha : a = d * q + r := (Nat.div_add_mod a d).symm
  have hr : r < d := Nat.mod_lt a hdpos
  have hdiv : ∀ c : ℕ, (c * a) / d = c * q + (c * r) / d := by
    intro c
    have h1 : c * a = d * (c * q) + c * r := by rw [ha]; ring
    rw [h1, Nat.mul_add_div hdpos]
  rw [hdiv 30, hdiv 15, hdiv 10, hdiv 6]
  have h15 : 15 * r / d = 30 * r / d / 2 := by
    rw [Nat.div_div_eq_div_mul, show d * 2 = 2 * d by ring,
      show 30 * r = 2 * (15 * r) by ring, Nat.mul_div_mul_left _ _ (by omega : 0 < 2)]
  have h10 : 10 * r / d = 30 * r / d / 3 := by
    rw [Nat.div_div_eq_div_mul, show d * 3 = 3 * d by ring,
      show 30 * r = 3 * (10 * r) by ring, Nat.mul_div_mul_left _ _ (by omega : 0 < 3)]
  have h6 : 6 * r / d = 30 * r / d / 5 := by
    rw [Nat.div_div_eq_div_mul, show d * 5 = 5 * d by ring,
      show 30 * r = 5 * (6 * r) by ring, Nat.mul_div_mul_left _ _ (by omega : 0 < 5)]
  have h30lt : 30 * r / d < 30 := Nat.div_lt_of_lt_mul (by omega)
  rw [h15, h10, h6]
  have hfin : ∀ k < 30, k / 2 + k / 3 + k / 5 ≤ k ∧ k ≤ k / 2 + k / 3 + k / 5 + 1 := by decide
  have hk := hfin (30 * r / d) h30lt
  omega

private def chebDen (n : ℕ) : ℕ :=
  (15 * n).factorial * (10 * n).factorial * (6 * n).factorial

private def chebNum (n : ℕ) : ℕ :=
  (30 * n).factorial * n.factorial

private def chebT (n : ℕ) : ℕ := chebNum n / chebDen n

private lemma chebDen_pos (n : ℕ) : 0 < chebDen n := by
  unfold chebDen
  exact Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)

private lemma chebNum_pos (n : ℕ) : 0 < chebNum n := by
  unfold chebNum
  exact Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)

private lemma factorization_cheb_bounds (n p : ℕ) (hp : p.Prime) :
    (chebDen n).factorization p ≤ (chebNum n).factorization p ∧
    (chebNum n).factorization p ≤ (chebDen n).factorization p + Nat.log p (30 * n) := by
  have : Fact p.Prime := ⟨hp⟩
  set K := Nat.log p (30 * n) + 1
  have hfact : ∀ m ≤ 30 * n, (m.factorial).factorization p = ∑ j ∈ Finset.Ico 1 K, m / p ^ j := by
    intro m hm
    rw [Nat.factorization_def m.factorial hp, padicValNat_factorial]
    exact lt_of_le_of_lt (Nat.log_mono_right hm) (Nat.lt_succ_self _)
  have hnum : (chebNum n).factorization p =
      ∑ j ∈ Finset.Ico 1 K, ((30 * n) / p ^ j + n / p ^ j) := by
    unfold chebNum
    rw [Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
      Finsupp.coe_add, Pi.add_apply, hfact (30 * n) le_rfl, hfact n (by omega),
      ← Finset.sum_add_distrib]
  have hden : (chebDen n).factorization p =
      ∑ j ∈ Finset.Ico 1 K, ((15 * n) / p ^ j + (10 * n) / p ^ j + (6 * n) / p ^ j) := by
    unfold chebDen
    rw [Nat.factorization_mul (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
        (Nat.factorial_ne_zero _),
      Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
      Finsupp.coe_add, Finsupp.coe_add, Pi.add_apply, Pi.add_apply,
      hfact (15 * n) (by omega), hfact (10 * n) (by omega), hfact (6 * n) (by omega),
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  rw [hnum, hden]
  constructor
  · exact Finset.sum_le_sum fun j _ => (floor30_bounds n (p ^ j)).1
  · calc ∑ j ∈ Finset.Ico 1 K, ((30 * n) / p ^ j + n / p ^ j)
        ≤ ∑ j ∈ Finset.Ico 1 K, (((15 * n) / p ^ j + (10 * n) / p ^ j + (6 * n) / p ^ j) + 1) :=
          Finset.sum_le_sum fun j _ => (floor30_bounds n (p ^ j)).2
      _ = (∑ j ∈ Finset.Ico 1 K, ((15 * n) / p ^ j + (10 * n) / p ^ j + (6 * n) / p ^ j)) +
            Nat.log p (30 * n) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
          simp [K]

private lemma chebDen_dvd_chebNum (n : ℕ) : chebDen n ∣ chebNum n := by
  rw [← Nat.factorization_prime_le_iff_dvd (chebDen_pos n).ne' (chebNum_pos n).ne']
  intro p hp
  exact (factorization_cheb_bounds n p hp).1

private lemma chebT_mul_chebDen (n : ℕ) : chebT n * chebDen n = chebNum n :=
  Nat.div_mul_cancel (chebDen_dvd_chebNum n)

private lemma chebT_pos (n : ℕ) : 0 < chebT n := by
  have h := chebT_mul_chebDen n
  have hnum := chebNum_pos n
  by_contra h0
  push Not at h0
  have : chebT n = 0 := by omega
  rw [this, zero_mul] at h
  omega

private lemma chebT_dvd_lcmUpto (n : ℕ) : chebT n ∣ Nat.lcmUpto (30 * n) := by
  rw [← Nat.factorization_prime_le_iff_dvd (chebT_pos n).ne' (Nat.lcmUpto_ne_zero (30 * n))]
  intro p hp
  rw [Nat.factorization_lcmUpto (30 * n) hp]
  have hmul := congrArg (fun x => x.factorization p) (chebT_mul_chebDen n)
  rw [Nat.factorization_mul (chebT_pos n).ne' (chebDen_pos n).ne', Finsupp.coe_add,
    Pi.add_apply] at hmul
  have hb := (factorization_cheb_bounds n p hp).2
  omega

private lemma chebT_le_lcmUpto (n : ℕ) : chebT n ≤ Nat.lcmUpto (30 * n) :=
  Nat.le_of_dvd (Nat.lcmUpto_pos (30 * n)) (chebT_dvd_lcmUpto n)

private lemma factorial_add_6 (m : ℕ) :
    (m + 6).factorial =
      (m + 6) * (m + 5) * (m + 4) * (m + 3) * (m + 2) * (m + 1) * m.factorial := by
  simp only [Nat.factorial_succ, mul_assoc]

private lemma factorial_add_10 (m : ℕ) :
    (m + 10).factorial =
      (m + 10) * (m + 9) * (m + 8) * (m + 7) * (m + 6) * (m + 5) * (m + 4) * (m + 3) *
        (m + 2) * (m + 1) * m.factorial := by
  simp only [Nat.factorial_succ, mul_assoc]

private lemma factorial_add_15 (m : ℕ) :
    (m + 15).factorial =
      (m + 15) * (m + 14) * (m + 13) * (m + 12) * (m + 11) * (m + 10) * (m + 9) * (m + 8) *
        (m + 7) * (m + 6) * (m + 5) * (m + 4) * (m + 3) * (m + 2) * (m + 1) * m.factorial := by
  simp only [Nat.factorial_succ, mul_assoc]

private lemma factorial_add_30 (m : ℕ) :
    (m + 30).factorial =
      (m + 30) * (m + 29) * (m + 28) * (m + 27) * (m + 26) * (m + 25) * (m + 24) * (m + 23) *
        (m + 22) * (m + 21) * (m + 20) * (m + 19) * (m + 18) * (m + 17) * (m + 16) *
        (m + 15).factorial := by
  simp only [Nat.factorial_succ, mul_assoc]

private lemma cheb_poly_ineq (n : ℕ) :
    58320000 * n * (5 * n + 1) * (5 * n + 2) * (5 * n + 3) * (5 * n + 4) *
        (3 * n + 1) * (2 * n + 1) * (3 * n + 2) ≤
      (30 * n + 1) * (30 * n + 7) * (30 * n + 11) * (30 * n + 13) *
        (30 * n + 17) * (30 * n + 19) * (30 * n + 23) * (30 * n + 29) := by
  have h :
      (30 * n + 1) * (30 * n + 7) * (30 * n + 11) * (30 * n + 13) *
          (30 * n + 17) * (30 * n + 19) * (30 * n + 23) * (30 * n + 29) =
        58320000 * n * (5 * n + 1) * (5 * n + 2) * (5 * n + 3) * (5 * n + 4) *
          (3 * n + 1) * (2 * n + 1) * (3 * n + 2) +
          (215656441 + 6905862000 * n + 69721362000 * n ^ 2 + 337332600000 * n ^ 3 +
            891367740000 * n ^ 4 + 1319490000000 * n ^ 5 + 1027890000000 * n ^ 6 +
            328050000000 * n ^ 7) := by
    ring
  omega

private def chebP15 (n : ℕ) : ℕ :=
  (15 * n + 15) * (15 * n + 14) * (15 * n + 13) * (15 * n + 12) * (15 * n + 11) *
  (15 * n + 10) * (15 * n + 9) * (15 * n + 8) * (15 * n + 7) * (15 * n + 6) *
  (15 * n + 5) * (15 * n + 4) * (15 * n + 3) * (15 * n + 2) * (15 * n + 1)

private def chebP10o (n : ℕ) : ℕ :=
  (10 * n + 9) * (10 * n + 7) * (10 * n + 5) * (10 * n + 3) * (10 * n + 1)

private def chebP6o (n : ℕ) : ℕ := (6 * n + 5) * (6 * n + 1)

private def chebQ5 (n : ℕ) : ℕ := (5 * n + 1) * (5 * n + 2) * (5 * n + 3) * (5 * n + 4)

private def chebQ32 (n : ℕ) : ℕ := (3 * n + 1) * (2 * n + 1) * (3 * n + 2)

private def chebR (n : ℕ) : ℕ :=
  (30 * n + 1) * (30 * n + 7) * (30 * n + 11) * (30 * n + 13) *
  (30 * n + 17) * (30 * n + 19) * (30 * n + 23) * (30 * n + 29)

private lemma chebP15_eq (n : ℕ) :
    chebP15 n =
      (15 * n + 15) * (15 * n + 14) * (15 * n + 13) * (15 * n + 12) * (15 * n + 11) *
      (15 * n + 10) * (15 * n + 9) * (15 * n + 8) * (15 * n + 7) * (15 * n + 6) *
      (15 * n + 5) * (15 * n + 4) * (15 * n + 3) * (15 * n + 2) * (15 * n + 1) := rfl

private lemma chebT_h10 (n : ℕ) :
    (10 * n + 10) * (10 * n + 9) * (10 * n + 8) * (10 * n + 7) * (10 * n + 6) *
      (10 * n + 5) * (10 * n + 4) * (10 * n + 3) * (10 * n + 2) * (10 * n + 1) =
    160 * (n + 1) * chebQ5 n * chebP10o n := by
  have split10 (b10 b9 b8 b7 b6 b5 b4 b3 b2 b1 : ℕ) :
      b10 * b9 * b8 * b7 * b6 * b5 * b4 * b3 * b2 * b1 =
      (b10 * b8 * b6 * b4 * b2) * (b9 * b7 * b5 * b3 * b1) := by ring
  have f10 (a b c d e : ℕ) :
      (10 * a) * (2 * b) * (2 * c) * (2 * d) * (2 * e) = 160 * a * (e * d * c * b) := by ring
  have h1 : (10 * n + 10) * (10 * n + 8) * (10 * n + 6) * (10 * n + 4) * (10 * n + 2) =
      160 * (n + 1) * chebQ5 n := by
    rw [show 10 * n + 10 = 10 * (n + 1) by omega,
        show 10 * n + 8 = 2 * (5 * n + 4) by omega,
        show 10 * n + 6 = 2 * (5 * n + 3) by omega,
        show 10 * n + 4 = 2 * (5 * n + 2) by omega,
        show 10 * n + 2 = 2 * (5 * n + 1) by omega]
    exact f10 (n + 1) (5 * n + 4) (5 * n + 3) (5 * n + 2) (5 * n + 1)
  rw [split10, h1]
  rfl

private lemma chebT_h6 (n : ℕ) :
    (6 * n + 6) * (6 * n + 5) * (6 * n + 4) * (6 * n + 3) * (6 * n + 2) * (6 * n + 1) =
    72 * (n + 1) * chebQ32 n * chebP6o n := by
  have split6 (b6 b5 b4 b3 b2 b1 : ℕ) :
      b6 * b5 * b4 * b3 * b2 * b1 = (b6 * b4 * b3 * b2) * (b5 * b1) := by ring
  have f6 (a b c d : ℕ) :
      (6 * a) * (2 * b) * (3 * c) * (2 * d) = 72 * a * (d * c * b) := by ring
  have h1 : (6 * n + 6) * (6 * n + 4) * (6 * n + 3) * (6 * n + 2) =
      72 * (n + 1) * chebQ32 n := by
    rw [show 6 * n + 6 = 6 * (n + 1) by omega,
        show 6 * n + 4 = 2 * (3 * n + 2) by omega,
        show 6 * n + 3 = 3 * (2 * n + 1) by omega,
        show 6 * n + 2 = 2 * (3 * n + 1) by omega]
    exact f6 (n + 1) (3 * n + 2) (2 * n + 1) (3 * n + 1)
  rw [split6, h1]
  rfl

private lemma chebT_hEven (n : ℕ) :
    ((30 * n + 30) * (30 * n + 28) * (30 * n + 26) * (30 * n + 24) * (30 * n + 22)) *
    ((30 * n + 20) * (30 * n + 18) * (30 * n + 16) * (30 * n + 14) * (30 * n + 12)) *
    ((30 * n + 10) * (30 * n + 8) * (30 * n + 6) * (30 * n + 4) * (30 * n + 2)) =
    32768 * chebP15 n := by
  have f2 (a b c d e : ℕ) :
      (2 * a) * (2 * b) * (2 * c) * (2 * d) * (2 * e) = 32 * (a * b * c * d * e) := by ring
  have e1 : (30 * n + 30) * (30 * n + 28) * (30 * n + 26) * (30 * n + 24) * (30 * n + 22) =
      32 * ((15 * n + 15) * (15 * n + 14) * (15 * n + 13) * (15 * n + 12) * (15 * n + 11)) := by
    rw [show 30 * n + 30 = 2 * (15 * n + 15) by omega,
        show 30 * n + 28 = 2 * (15 * n + 14) by omega,
        show 30 * n + 26 = 2 * (15 * n + 13) by omega,
        show 30 * n + 24 = 2 * (15 * n + 12) by omega,
        show 30 * n + 22 = 2 * (15 * n + 11) by omega]
    exact f2 _ _ _ _ _
  have e2 : (30 * n + 20) * (30 * n + 18) * (30 * n + 16) * (30 * n + 14) * (30 * n + 12) =
      32 * ((15 * n + 10) * (15 * n + 9) * (15 * n + 8) * (15 * n + 7) * (15 * n + 6)) := by
    rw [show 30 * n + 20 = 2 * (15 * n + 10) by omega,
        show 30 * n + 18 = 2 * (15 * n + 9) by omega,
        show 30 * n + 16 = 2 * (15 * n + 8) by omega,
        show 30 * n + 14 = 2 * (15 * n + 7) by omega,
        show 30 * n + 12 = 2 * (15 * n + 6) by omega]
    exact f2 _ _ _ _ _
  have e3 : (30 * n + 10) * (30 * n + 8) * (30 * n + 6) * (30 * n + 4) * (30 * n + 2) =
      32 * ((15 * n + 5) * (15 * n + 4) * (15 * n + 3) * (15 * n + 2) * (15 * n + 1)) := by
    rw [show 30 * n + 10 = 2 * (15 * n + 5) by omega,
        show 30 * n + 8 = 2 * (15 * n + 4) by omega,
        show 30 * n + 6 = 2 * (15 * n + 3) by omega,
        show 30 * n + 4 = 2 * (15 * n + 2) by omega,
        show 30 * n + 2 = 2 * (15 * n + 1) by omega]
    exact f2 _ _ _ _ _
  have hmul32 (a b c : ℕ) : 32 * a * (32 * b) * (32 * c) = 32768 * (a * b * c) := by ring
  rw [e1, e2, e3, hmul32]
  exact congrArg (32768 * ·) (by unfold chebP15; simp only [mul_assoc])

private lemma chebT_hM3 (n : ℕ) :
    (30 * n + 27) * (30 * n + 21) * (30 * n + 15) * (30 * n + 9) * (30 * n + 3) =
    243 * chebP10o n := by
  have f3 (a b c d e : ℕ) :
      (3 * a) * (3 * b) * (3 * c) * (3 * d) * (3 * e) = 243 * (a * b * c * d * e) := by ring
  rw [show 30 * n + 27 = 3 * (10 * n + 9) by omega,
      show 30 * n + 21 = 3 * (10 * n + 7) by omega,
      show 30 * n + 15 = 3 * (10 * n + 5) by omega,
      show 30 * n + 9 = 3 * (10 * n + 3) by omega,
      show 30 * n + 3 = 3 * (10 * n + 1) by omega]
  exact f3 _ _ _ _ _

private lemma chebT_hM5 (n : ℕ) :
    (30 * n + 25) * (30 * n + 5) = 25 * chebP6o n := by
  have f5 (a b : ℕ) : (5 * a) * (5 * b) = 25 * (a * b) := by ring
  rw [show 30 * n + 25 = 5 * (6 * n + 5) by omega,
      show 30 * n + 5 = 5 * (6 * n + 1) by omega]
  exact f5 _ _

private lemma chebT_h30 (n : ℕ) :
    (30 * n + 30) * (30 * n + 29) * (30 * n + 28) * (30 * n + 27) * (30 * n + 26) *
      (30 * n + 25) * (30 * n + 24) * (30 * n + 23) * (30 * n + 22) * (30 * n + 21) *
      (30 * n + 20) * (30 * n + 19) * (30 * n + 18) * (30 * n + 17) * (30 * n + 16) *
      ((30 * n + 15) * (30 * n + 14) * (30 * n + 13) * (30 * n + 12) * (30 * n + 11) *
        (30 * n + 10) * (30 * n + 9) * (30 * n + 8) * (30 * n + 7) * (30 * n + 6) *
        (30 * n + 5) * (30 * n + 4) * (30 * n + 3) * (30 * n + 2) * (30 * n + 1) *
        (30 * n).factorial) =
    chebR n * (199065600 * chebP15 n * chebP10o n * chebP6o n) * (30 * n).factorial := by
  have hgrp :
      (30 * n + 30) * (30 * n + 29) * (30 * n + 28) * (30 * n + 27) * (30 * n + 26) *
        (30 * n + 25) * (30 * n + 24) * (30 * n + 23) * (30 * n + 22) * (30 * n + 21) *
        (30 * n + 20) * (30 * n + 19) * (30 * n + 18) * (30 * n + 17) * (30 * n + 16) *
        ((30 * n + 15) * (30 * n + 14) * (30 * n + 13) * (30 * n + 12) * (30 * n + 11) *
          (30 * n + 10) * (30 * n + 9) * (30 * n + 8) * (30 * n + 7) * (30 * n + 6) *
          (30 * n + 5) * (30 * n + 4) * (30 * n + 3) * (30 * n + 2) * (30 * n + 1) *
          (30 * n).factorial) =
      ((30 * n + 30) * (30 * n + 29) * (30 * n + 28) * (30 * n + 27) * (30 * n + 26) *
        (30 * n + 25) * (30 * n + 24) * (30 * n + 23) * (30 * n + 22) * (30 * n + 21)) *
      ((30 * n + 20) * (30 * n + 19) * (30 * n + 18) * (30 * n + 17) * (30 * n + 16) *
        (30 * n + 15) * (30 * n + 14) * (30 * n + 13) * (30 * n + 12) * (30 * n + 11)) *
      ((30 * n + 10) * (30 * n + 9) * (30 * n + 8) * (30 * n + 7) * (30 * n + 6) *
        (30 * n + 5) * (30 * n + 4) * (30 * n + 3) * (30 * n + 2) * (30 * n + 1)) *
      (30 * n).factorial := by
    simp only [mul_assoc]
  have splitA (a30 a29 a28 a27 a26 a25 a24 a23 a22 a21 : ℕ) :
      a30 * a29 * a28 * a27 * a26 * a25 * a24 * a23 * a22 * a21 =
      (a23 * a29) * (a30 * a28 * a26 * a24 * a22) * (a27 * a21) * a25 := by ring
  have splitB (a20 a19 a18 a17 a16 a15 a14 a13 a12 a11 : ℕ) :
      a20 * a19 * a18 * a17 * a16 * a15 * a14 * a13 * a12 * a11 =
      (a11 * a13 * a17 * a19) * (a20 * a18 * a16 * a14 * a12) * a15 := by ring
  have splitC (a10 a9 a8 a7 a6 a5 a4 a3 a2 a1 : ℕ) :
      a10 * a9 * a8 * a7 * a6 * a5 * a4 * a3 * a2 * a1 =
      (a1 * a7) * (a10 * a8 * a6 * a4 * a2) * (a9 * a3) * a5 := by ring
  have hcombine (r1 r2 r3 e1 e2 e3 m1 m2 m3 k1 k3 f : ℕ) :
      (r3 * e1 * m1 * k1) * (r2 * e2 * m2) * (r1 * e3 * m3 * k3) * f =
      (r1 * r2 * r3) * (e1 * e2 * e3) * (m1 * m2 * m3) * (k1 * k3) * f := by ring
  have hR_eq :
      ((30 * n + 1) * (30 * n + 7)) *
      ((30 * n + 11) * (30 * n + 13) * (30 * n + 17) * (30 * n + 19)) *
      ((30 * n + 23) * (30 * n + 29)) = chebR n := by
    unfold chebR; simp only [mul_assoc]
  have hM3_eq :
      ((30 * n + 27) * (30 * n + 21)) * (30 * n + 15) * ((30 * n + 9) * (30 * n + 3)) =
      (30 * n + 27) * (30 * n + 21) * (30 * n + 15) * (30 * n + 9) * (30 * n + 3) := by
    simp only [mul_assoc]
  have hcomb (r a b c f : ℕ) :
      r * (32768 * a) * (243 * b) * (25 * c) * f = r * (199065600 * a * b * c) * f := by ring
  rw [hgrp,
    splitA (30 * n + 30) (30 * n + 29) (30 * n + 28) (30 * n + 27) (30 * n + 26)
           (30 * n + 25) (30 * n + 24) (30 * n + 23) (30 * n + 22) (30 * n + 21),
    splitB (30 * n + 20) (30 * n + 19) (30 * n + 18) (30 * n + 17) (30 * n + 16)
           (30 * n + 15) (30 * n + 14) (30 * n + 13) (30 * n + 12) (30 * n + 11),
    splitC (30 * n + 10) (30 * n + 9) (30 * n + 8) (30 * n + 7) (30 * n + 6)
           (30 * n + 5) (30 * n + 4) (30 * n + 3) (30 * n + 2) (30 * n + 1),
    hcombine
      ((30 * n + 1) * (30 * n + 7))
      ((30 * n + 11) * (30 * n + 13) * (30 * n + 17) * (30 * n + 19))
      ((30 * n + 23) * (30 * n + 29))
      ((30 * n + 30) * (30 * n + 28) * (30 * n + 26) * (30 * n + 24) * (30 * n + 22))
      ((30 * n + 20) * (30 * n + 18) * (30 * n + 16) * (30 * n + 14) * (30 * n + 12))
      ((30 * n + 10) * (30 * n + 8) * (30 * n + 6) * (30 * n + 4) * (30 * n + 2))
      ((30 * n + 27) * (30 * n + 21))
      (30 * n + 15)
      ((30 * n + 9) * (30 * n + 3))
      (30 * n + 25)
      (30 * n + 5)
      (30 * n).factorial,
    hR_eq, hM3_eq, chebT_hEven, chebT_hM3, chebT_hM5]
  exact hcomb (chebR n) (chebP15 n) (chebP10o n) (chebP6o n) (30 * n).factorial

private lemma chebT_step (n : ℕ) :
    1007769600000 * (n * chebT n) ≤ (n + 1) * chebT (n + 1) := by
  have hpos : 0 < chebDen (n + 1) * chebDen n := Nat.mul_pos (chebDen_pos _) (chebDen_pos _)
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  have hLHS : 1007769600000 * (n * chebT n) * (chebDen (n + 1) * chebDen n) =
      1007769600000 * n * chebNum n * chebDen (n + 1) := by
    calc 1007769600000 * (n * chebT n) * (chebDen (n + 1) * chebDen n)
        = 1007769600000 * n * (chebT n * chebDen n) * chebDen (n + 1) := by ring
      _ = 1007769600000 * n * chebNum n * chebDen (n + 1) := by rw [chebT_mul_chebDen]
  have hRHS : (n + 1) * chebT (n + 1) * (chebDen (n + 1) * chebDen n) =
      (n + 1) * chebNum (n + 1) * chebDen n := by
    calc (n + 1) * chebT (n + 1) * (chebDen (n + 1) * chebDen n)
        = (n + 1) * (chebT (n + 1) * chebDen (n + 1)) * chebDen n := by ring
      _ = (n + 1) * chebNum (n + 1) * chebDen n := by rw [chebT_mul_chebDen]
  rw [hLHS, hRHS]
  unfold chebNum chebDen
  rw [show 30 * (n + 1) = 30 * n + 30 by omega,
    show 15 * (n + 1) = 15 * n + 15 by omega,
    show 10 * (n + 1) = 10 * n + 10 by omega,
    show 6 * (n + 1) = 6 * n + 6 by omega,
    factorial_add_30, factorial_add_15 (30 * n), factorial_add_15 (15 * n),
    factorial_add_10 (10 * n), factorial_add_6 (6 * n), Nat.factorial_succ,
    ← chebP15_eq n, chebT_h10, chebT_h6, chebT_h30]
  have hL_aux (m f30 fn f15 f10 f6 p15 p10o p6o q5 q32 : ℕ) :
      1007769600000 * m * (f30 * fn) *
        (p15 * f15 * (160 * (m + 1) * q5 * p10o * f10) * (72 * (m + 1) * q32 * p6o * f6)) =
      (58320000 * m * q5 * q32) *
        (199065600 * (m + 1) * (m + 1) * p15 * p10o * p6o * (f30 * fn * (f15 * f10 * f6))) := by
    ring
  have hR_aux (m f30 fn f15 f10 f6 p15 p10o p6o r : ℕ) :
      (m + 1) * (r * (199065600 * p15 * p10o * p6o) * f30 * ((m + 1) * fn)) * (f15 * f10 * f6) =
      r * (199065600 * (m + 1) * (m + 1) * p15 * p10o * p6o * (f30 * fn * (f15 * f10 * f6))) := by
    ring
  rw [hL_aux n (30 * n).factorial n.factorial (15 * n).factorial (10 * n).factorial
      (6 * n).factorial (chebP15 n) (chebP10o n) (chebP6o n) (chebQ5 n) (chebQ32 n),
    hR_aux n (30 * n).factorial n.factorial (15 * n).factorial (10 * n).factorial
      (6 * n).factorial (chebP15 n) (chebP10o n) (chebP6o n) (chebR n)]
  refine Nat.mul_le_mul_right _ ?_
  have hQ : 58320000 * n * chebQ5 n * chebQ32 n =
      58320000 * n * (5 * n + 1) * (5 * n + 2) * (5 * n + 3) * (5 * n + 4) *
        (3 * n + 1) * (2 * n + 1) * (3 * n + 2) := by
    unfold chebQ5 chebQ32; simp only [mul_assoc]
  rw [hQ]
  exact cheb_poly_ineq n

private lemma chebT_lower (n : ℕ) (hn : 1 ≤ n) :
    1007769600000 ^ n ≤ 15 * n * chebT n := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm
    · decide
    · have hm1 : 1 ≤ m := by omega
      have h1 := ih hm1
      have h2 := chebT_step m
      calc 1007769600000 ^ (m + 1)
          = 1007769600000 * 1007769600000 ^ m := by ring
        _ ≤ 1007769600000 * (15 * m * chebT m) := Nat.mul_le_mul_left _ h1
        _ = 15 * (1007769600000 * (m * chebT m)) := by ring
        _ ≤ 15 * ((m + 1) * chebT (m + 1)) := Nat.mul_le_mul_left _ h2
        _ = 15 * (m + 1) * chebT (m + 1) := by ring

/-! ### Part 3: Concrete logarithm bounds and lower bound `a i ≥ (91/100) * i^2 / (2 log i)` -/

private lemma log_chebC_ge : (138 / 5 : ℝ) ≤ Real.log 1007769600000 := by
  have he : Real.exp 1 < 2719 / 1000 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hpow : Real.exp 138 < (1007769600000 : ℝ) ^ 5 := by
    calc Real.exp 138 = (Real.exp 1) ^ 138 := by rw [← Real.exp_nat_mul]; norm_num
      _ < (2719 / 1000 : ℝ) ^ 138 := by gcongr
      _ < (1007769600000 : ℝ) ^ 5 := by norm_num
  have hlog := Real.log_lt_log (Real.exp_pos 138) hpow
  rw [Real.log_exp, Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma log_74_lt : Real.log 74 < 87 / 20 := by
  have he : (271 / 100 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hpow : (74 : ℝ) ^ 20 < Real.exp 87 := by
    calc (74 : ℝ) ^ 20 < (271 / 100 : ℝ) ^ 87 := by norm_num
      _ < (Real.exp 1) ^ 87 := by gcongr
      _ = Real.exp 87 := by rw [← Real.exp_nat_mul]; norm_num
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_exp] at hlog
  push_cast at hlog
  linarith

private lemma log_75_lt : Real.log 75 < 5 := by
  have he : (27 / 10 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hpow : (75 : ℝ) < Real.exp 5 := by
    calc (75 : ℝ) < (27 / 10 : ℝ) ^ 5 := by norm_num
      _ < (Real.exp 1) ^ 5 := by gcongr
      _ = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
  have hlog := Real.log_lt_log (by positivity) hpow
  rwa [Real.log_exp] at hlog

private lemma log_262143_lt : Real.log 262143 < 13 := by
  have he : (27 / 10 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hpow : (262143 : ℝ) < Real.exp 13 := by
    calc (262143 : ℝ) < (27 / 10 : ℝ) ^ 13 := by norm_num
      _ < (Real.exp 1) ^ 13 := by gcongr
      _ = Real.exp 13 := by rw [← Real.exp_nat_mul]; norm_num
  have hlog := Real.log_lt_log (by positivity) hpow
  rwa [Real.log_exp] at hlog

private lemma log_4_gt : (4 / 3 : ℝ) < Real.log 4 := by
  have he : Real.exp 1 < 272 / 100 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hpow : Real.exp 4 < (4 : ℝ) ^ 3 := by
    calc Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      _ < (272 / 100 : ℝ) ^ 4 := by gcongr
      _ < (4 : ℝ) ^ 3 := by norm_num
  have hlog := Real.log_lt_log (Real.exp_pos 4) hpow
  rw [Real.log_exp, Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma a_lower_bound {i : ℕ} (hi : 75 ≤ i) :
    (91 / 100 : ℝ) * (i : ℝ) ^ 2 ≤ (a i : ℝ) * (2 * Real.log (i : ℝ)) := by
  set n := (i ^ 2 - 1) / 30
  have hi2 : 5625 ≤ i ^ 2 := by nlinarith
  have hn1 : 1 ≤ n := by omega
  have h30le : 30 * n ≤ i ^ 2 - 1 := Nat.mul_div_le (i ^ 2 - 1) 30
  have h30ge : i ^ 2 ≤ 30 * n + 30 := by
    have := Nat.lt_div_mul_add (by omega : 0 < 30) (a := i ^ 2 - 1)
    omega
  have h15lt : 15 * n < i ^ 2 := by omega
  have h15pos : 0 < 15 * n := by omega
  have h30pos : 0 < 30 * n := by omega
  have hT := chebT_lower n hn1
  have hlcm := chebT_le_lcmUpto n
  have hcomb : 1007769600000 ^ n ≤ 15 * n * Nat.lcmUpto (30 * n) :=
    hT.trans (Nat.mul_le_mul_left (15 * n) hlcm)
  have hcombR : ((1007769600000 : ℝ) ^ n) ≤
      (15 * n : ℕ) * (Nat.lcmUpto (30 * n) : ℝ) := by
    exact_mod_cast hcomb
  have hlog := Real.log_le_log (by positivity) hcombR
  rw [Real.log_pow, Real.log_mul (by exact_mod_cast h15pos.ne')
    (by exact_mod_cast (Nat.lcmUpto_ne_zero (30 * n))),
    ← Chebyshev.psi_eq_log_lcmUpto] at hlog
  have hpsi := Chebyshev.psi_le_primeCounting_mul_log (30 * n)
  have hpi_le : Nat.primeCounting (30 * n) ≤ a i := by
    rw [a, Nat.primesBelow_card_eq_primeCounting', ← Nat.primeCounting_sub_one]
    exact Nat.monotone_primeCounting h30le
  have hlog30_le : Real.log ((30 * n : ℕ) : ℝ) ≤ 2 * Real.log (i : ℝ) := by
    have h1 : ((30 * n : ℕ) : ℝ) ≤ (i : ℝ) ^ 2 := by exact_mod_cast (show 30 * n ≤ i ^ 2 by omega)
    calc Real.log ((30 * n : ℕ) : ℝ)
        ≤ Real.log ((i : ℝ) ^ 2) := Real.log_le_log (by exact_mod_cast h30pos) h1
      _ = 2 * Real.log (i : ℝ) := by rw [Real.log_pow]; ring
  have hlog15_le : Real.log ((15 * n : ℕ) : ℝ) ≤ 2 * Real.log (i : ℝ) := by
    have h1 : ((15 * n : ℕ) : ℝ) ≤ (i : ℝ) ^ 2 := by exact_mod_cast h15lt.le
    calc Real.log ((15 * n : ℕ) : ℝ)
        ≤ Real.log ((i : ℝ) ^ 2) := Real.log_le_log (by exact_mod_cast h15pos) h1
      _ = 2 * Real.log (i : ℝ) := by rw [Real.log_pow]; ring
  have ha_mul : (Nat.primeCounting (30 * n) : ℝ) * Real.log ((30 * n : ℕ) : ℝ) ≤
      (a i : ℝ) * (2 * Real.log (i : ℝ)) := by
    have hlog30_nn : 0 ≤ Real.log ((30 * n : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ 30 * n by omega))
    exact mul_le_mul (by exact_mod_cast hpi_le) hlog30_le hlog30_nn (Nat.cast_nonneg _)
  have hlogi_le : Real.log (i : ℝ) ≤ 5 + (i : ℝ) / 75 := by
    have hiR : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
    have hdiv : Real.log ((i : ℝ) / 75) ≤ (i : ℝ) / 75 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div hiR.ne' (by norm_num)] at hdiv
    linarith [log_75_lt]
  have hnR : ((i : ℝ) ^ 2 - 30) / 30 ≤ (n : ℝ) := by
    have : (i : ℝ) ^ 2 ≤ 30 * (n : ℝ) + 30 := by exact_mod_cast h30ge
    linarith
  have hiR75 : (75 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  have hC := log_chebC_ge
  have hmain : (n : ℝ) * (138 / 5) ≤ (n : ℝ) * Real.log 1007769600000 :=
    mul_le_mul_of_nonneg_left hC (Nat.cast_nonneg n)
  nlinarith

private lemma inv_a_le {i : ℕ} (hi : 75 ≤ i) :
    (1 : ℝ) / a i ≤ (200 / 91 : ℝ) * (Real.log (i : ℝ) / (i : ℝ) ^ 2) := by
  have hlb := a_lower_bound hi
  have hiR : (75 : ℝ) ≤ i := by exact_mod_cast hi
  have hlogpos : 0 < Real.log (i : ℝ) := Real.log_pos (by linarith)
  have hapos : (0 : ℝ) < a i := by
    by_contra h
    push Not at h
    have : (a i : ℝ) * (2 * Real.log (i : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h (by positivity)
    nlinarith
  rw [div_le_iff₀ hapos]
  have hmul : (91 / 100 : ℝ) * (i : ℝ) ^ 2 * ((200 / 91 : ℝ) * (Real.log (i : ℝ) / (i : ℝ) ^ 2)) =
      2 * Real.log (i : ℝ) := by
    field_simp
    ring
  have h1 : (2 * Real.log (i : ℝ)) ≤
      (a i : ℝ) * (2 * Real.log (i : ℝ)) * ((200 / 91 : ℝ) * (Real.log (i : ℝ) / (i : ℝ) ^ 2)) :=
    calc 2 * Real.log (i : ℝ)
        = (91 / 100 : ℝ) * (i : ℝ) ^ 2 * ((200 / 91 : ℝ) * (Real.log (i : ℝ) / (i : ℝ) ^ 2)) :=
          hmul.symm
      _ ≤ (a i : ℝ) * (2 * Real.log (i : ℝ)) *
            ((200 / 91 : ℝ) * (Real.log (i : ℝ) / (i : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right hlb (by positivity)
  have h2 : 2 * Real.log (i : ℝ) ≤
      (2 * Real.log (i : ℝ)) * (((200 / 91 : ℝ) * (Real.log (i : ℝ) / (i : ℝ) ^ 2)) * a i) := by
    linarith
  nlinarith

/- ### Part 4: Pure-algebraic telescoping sum of `log i / i^2` -/

private noncomputable def F (m : ℕ) : ℝ := (1 + Real.log (m : ℝ)) / (m : ℝ)

private lemma log_div_sq_le_F_diff {i : ℕ} (hi : 4 ≤ i) :
    Real.log (i : ℝ) / (i : ℝ) ^ 2 ≤ F (i - 1) - F i := by
  have hiR : (4 : ℝ) ≤ i := by exact_mod_cast hi
  have hm_cast : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hm_pos : (0 : ℝ) < (i : ℝ) - 1 := by linarith
  have hi_pos : (0 : ℝ) < (i : ℝ) := by linarith
  have hlog4 : (4 / 3 : ℝ) < Real.log (i : ℝ) :=
    lt_of_lt_of_le log_4_gt (Real.log_le_log (by norm_num) hiR)
  have hlog_step : Real.log ((i : ℝ) / ((i : ℝ) - 1)) ≤ 1 / ((i : ℝ) - 1) := by
    have := Real.log_le_sub_one_of_pos (div_pos hi_pos hm_pos)
    have hsub : (i : ℝ) / ((i : ℝ) - 1) - 1 = 1 / ((i : ℝ) - 1) := by field_simp; ring
    linarith
  rw [Real.log_div hi_pos.ne' hm_pos.ne'] at hlog_step
  have hkey : ((i : ℝ) - 1) / (i : ℝ) * Real.log (i : ℝ) ≤
      (i : ℝ) * (1 + Real.log ((i : ℝ) - 1)) - ((i : ℝ) - 1) * (1 + Real.log (i : ℝ)) := by
    have h1 : (i : ℝ) * (Real.log (i : ℝ) - Real.log ((i : ℝ) - 1)) ≤ (i : ℝ) / ((i : ℝ) - 1) := by
      have := mul_le_mul_of_nonneg_left hlog_step hi_pos.le
      linarith [show (i : ℝ) * (1 / ((i : ℝ) - 1)) = (i : ℝ) / ((i : ℝ) - 1) by ring]
    have h2 : (i : ℝ) / ((i : ℝ) - 1) - 1 = 1 / ((i : ℝ) - 1) := by field_simp; ring
    have h3 : 1 / ((i : ℝ) - 1) ≤ Real.log (i : ℝ) / (i : ℝ) := by
      rw [div_le_div_iff₀ hm_pos hi_pos]
      nlinarith
    have h4 : ((i : ℝ) - 1) / (i : ℝ) * Real.log (i : ℝ) =
        Real.log (i : ℝ) - Real.log (i : ℝ) / (i : ℝ) := by field_simp
    linarith
  unfold F
  rw [hm_cast]
  have hdiff : (1 + Real.log ((i : ℝ) - 1)) / ((i : ℝ) - 1) - (1 + Real.log (i : ℝ)) / (i : ℝ) =
      ((i : ℝ) * (1 + Real.log ((i : ℝ) - 1)) - ((i : ℝ) - 1) * (1 + Real.log (i : ℝ))) /
        ((i : ℝ) * ((i : ℝ) - 1)) := by
    field_simp
  rw [hdiff]
  have htarget : Real.log (i : ℝ) / (i : ℝ) ^ 2 =
      (((i : ℝ) - 1) / (i : ℝ) * Real.log (i : ℝ)) / ((i : ℝ) * ((i : ℝ) - 1)) := by
    field_simp
  rw [htarget]
  exact div_le_div_of_nonneg_right hkey (by positivity)

private lemma sum_log_div_sq_lt (M K : ℕ) (hM : 5 ≤ M) :
    (∑ i ∈ Finset.Icc M K, Real.log (i : ℝ) / (i : ℝ) ^ 2) < F (M - 1) := by
  induction K with
  | zero =>
    have hempty : Finset.Icc M 0 = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hempty, Finset.sum_empty]
    unfold F
    have h1 : (1 : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ M - 1 by omega)
    have hlog : 0 ≤ Real.log ((M - 1 : ℕ) : ℝ) := Real.log_nonneg h1
    positivity
  | succ K ih =>
    by_cases hMK : K + 1 < M
    · have hempty : Finset.Icc M (K + 1) = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hempty, Finset.sum_empty]
      unfold F
      have h1 : (1 : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ M - 1 by omega)
      have hlog : 0 ≤ Real.log ((M - 1 : ℕ) : ℝ) := Real.log_nonneg h1
      positivity
    · have hle : ∀ n, M - 1 ≤ n →
          (∑ i ∈ Finset.Icc M n, Real.log (i : ℝ) / (i : ℝ) ^ 2) ≤ F (M - 1) - F n := by
        intro n hn
        induction n with
        | zero => omega
        | succ m ihm =>
          by_cases hm : m < M - 1
          · have : m + 1 = M - 1 := by omega
            rw [this, Finset.Icc_eq_empty (by omega), Finset.sum_empty, sub_self]
          · have hmge : M - 1 ≤ m := by omega
            have hm1 : M ≤ m + 1 := by omega
            have hIcc : Finset.Icc M (m + 1) = insert (m + 1) (Finset.Icc M m) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIcc, Finset.sum_insert (by simp)]
            have hstep := log_div_sq_le_F_diff (i := m + 1) (by omega)
            simp only [Nat.add_sub_cancel] at hstep
            linarith [ihm hmge]
      have hbound := hle (K + 1) (by omega)
      have hFpos : 0 < F (K + 1) := by
        unfold F
        have h1 : (1 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ K + 1 by omega)
        have hlog : 0 ≤ Real.log ((K + 1 : ℕ) : ℝ) := Real.log_nonneg h1
        positivity
      linarith

private lemma tail_bound (M K : ℕ) (hM : 75 ≤ M) :
    (∑ i ∈ Finset.Icc M K, (1 : ℝ) / a i) < (200 / 91 : ℝ) * F (M - 1) := by
  calc (∑ i ∈ Finset.Icc M K, (1 : ℝ) / a i)
      ≤ ∑ i ∈ Finset.Icc M K, (200 / 91 : ℝ) * (Real.log (i : ℝ) / (i : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun i hi => inv_a_le (le_trans hM (Finset.mem_Icc.mp hi).1)
    _ = (200 / 91 : ℝ) * ∑ i ∈ Finset.Icc M K, Real.log (i : ℝ) / (i : ℝ) ^ 2 := by
        rw [← Finset.mul_sum]
    _ < (200 / 91 : ℝ) * F (M - 1) := by
        exact mul_lt_mul_of_pos_left (sum_log_div_sq_lt M K (by omega)) (by norm_num)

private lemma tail_5_lt_one (K : ℕ) :
    (∑ i ∈ Finset.Icc 5 K, (1 : ℝ) / a i) < 1 := by
  by_cases hK : K ≤ 74
  · have hsub : Finset.Icc 5 K ⊆ Finset.Icc 5 74 := Finset.Icc_subset_Icc_right hK
    have hle : (∑ i ∈ Finset.Icc 5 K, (1 : ℝ) / a i) ≤ ∑ i ∈ Finset.Icc 5 74, (1 : ℝ) / a i :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    linarith [finite_sum_5_74]
  · have hsplit : Finset.Icc 5 K = Finset.Icc 5 74 ∪ Finset.Icc 75 K := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 5 74) (Finset.Icc 75 K) := by
      refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
      simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have ht := tail_bound 75 K le_rfl
    have hF74 : F 74 < (1 + 87 / 20) / 74 := by
      unfold F
      have h74 := log_74_lt
      norm_num at h74 ⊢
      linarith
    have hF74' : (200 / 91 : ℝ) * F 74 < 166 / 1000 := by
      have : (200 / 91 : ℝ) * ((1 + 87 / 20) / 74) < 166 / 1000 := by norm_num
      linarith [mul_lt_mul_of_pos_left hF74 (by norm_num : (0 : ℝ) < 200 / 91)]
    linarith [finite_sum_5_74]

private lemma tail_262144_lt (K : ℕ) :
    (∑ i ∈ Finset.Icc 262144 K, (1 : ℝ) / a i) < 1 / 3000 := by
  have ht := tail_bound 262144 K (by omega)
  have hF : F 262143 < 14 / 262143 := by
    unfold F
    have h := log_262143_lt
    norm_num at h ⊢
    linarith
  have h1 : (200 / 91 : ℝ) * F 262143 < 1 / 3000 := by
    have : (200 / 91 : ℝ) * (14 / 262143) < 1 / 3000 := by norm_num
    linarith [mul_lt_mul_of_pos_left hF (by norm_num : (0 : ℝ) < 200 / 91)]
  linarith

end OMA.P_OeisA38107_R2_H1

theorem OMA.solution : OMA.R_OeisA38107_conjecture_R2.H1 :=
  ⟨fun K => ⟨OMA.P_OeisA38107_R2_H1.tail_5_lt_one K, OMA.P_OeisA38107_R2_H1.tail_262144_lt K⟩,
    OMA.P_OeisA38107_R2_H1.finite_sum_3_17, OMA.P_OeisA38107_R2_H1.finite_sum_3_18,
    OMA.P_OeisA38107_R2_H1.finite_sum_4_73, OMA.P_OeisA38107_R2_H1.finite_sum_4_74⟩
