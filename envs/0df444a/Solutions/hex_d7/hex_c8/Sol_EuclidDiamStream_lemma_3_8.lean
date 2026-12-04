-- Prove2me | solution 1 for EuclidDiamStream.lemma_3_8
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T10:39:17.653294+00:00
-- url     : https://prove2.me/submissions/622e8444-d1a2-4fde-bc63-31ff95ad3eb6

import Mathlib

section
namespace EuclidDiamStream.Dev.L38

open Finset Polynomial

lemma alt_sum_poly (k : ℕ) (P : ℝ[X]) (hP : P.natDegree < k) :
    ∑ i ∈ range (k + 1), (-1 : ℝ) ^ i * (k.choose i : ℝ) * P.eval (i : ℝ) = 0 := by
  have h := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hP) 0
  rw [fwdDiff_iter_eq_sum_shift] at h
  simp only [zero_add, nsmul_eq_mul, mul_one, Pi.zero_apply, zsmul_eq_mul] at h
  have e : ∑ i ∈ range (k + 1), (-1 : ℝ) ^ i * (k.choose i : ℝ) * P.eval (i : ℝ)
      = (-1) ^ k * ∑ x ∈ range (k + 1), (((-1 : ℤ) ^ (k - x) * (k.choose x : ℤ) : ℤ) : ℝ)
          * P.eval (x : ℝ) := by
    rw [mul_sum]
    refine sum_congr rfl (fun i hi => ?_)
    have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have : (-1 : ℝ) ^ k * (-1) ^ (k - i) = (-1) ^ i := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hik
      rw [Nat.add_sub_cancel_left, pow_add, mul_assoc, ← mul_pow]
      simp
    push_cast
    rw [← this]; ring
  rw [e, h, mul_zero]

lemma beta_sum (k : ℕ) : ∀ a : ℕ, 0 < a →
    ∑ i ∈ range (k + 1), (-1 : ℝ) ^ i * (k.choose i : ℝ) / ((i : ℝ) + a)
      = (k.factorial : ℝ) * ((a - 1).factorial : ℝ) / ((a + k).factorial : ℝ) := by
  induction k with
  | zero =>
    intro a ha
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    have : (b.factorial : ℝ) ≠ 0 := by positivity
    simp [Nat.factorial_succ]
    field_simp
  | succ k ih =>
    intro a ha
    have split : ∑ i ∈ range (k + 1 + 1), (-1 : ℝ) ^ i * ((k + 1).choose i : ℝ) / ((i : ℝ) + a)
        = ∑ i ∈ range (k + 1), (-1 : ℝ) ^ i * (k.choose i : ℝ) / ((i : ℝ) + a)
          - ∑ i ∈ range (k + 1), (-1 : ℝ) ^ i * (k.choose i : ℝ) / ((i : ℝ) + (a + 1 : ℕ)) := by
      rw [sum_range_succ' _ (k + 1)]
      have e1 : ∀ i, (-1 : ℝ) ^ (i + 1) * ((k + 1).choose (i + 1) : ℝ) / (((i + 1 : ℕ) : ℝ) + a)
          = (-1) ^ (i + 1) * (k.choose (i + 1) : ℝ) / (((i + 1 : ℕ) : ℝ) + a)
            - (-1) ^ i * (k.choose i : ℝ) / ((i : ℝ) + (a + 1 : ℕ)) := by
        intro i
        rw [Nat.choose_succ_succ]
        have : (((i + 1 : ℕ) : ℝ) + a) = (i : ℝ) + (a + 1 : ℕ) := by push_cast; ring
        rw [this, pow_succ]; push_cast; ring
      simp only [e1]
      rw [sum_sub_distrib]
      have e2 : ∑ i ∈ range (k + 1), (-1 : ℝ) ^ i * (k.choose i : ℝ) / ((i : ℝ) + a)
          = ∑ i ∈ range (k + 1), (-1 : ℝ) ^ (i + 1) * (k.choose (i + 1) : ℝ) / (((i + 1 : ℕ) : ℝ) + a)
            + (-1) ^ 0 * ((k + 1).choose 0 : ℝ) / (((0 : ℕ) : ℝ) + a) := by
        have := sum_range_succ' (fun i => (-1 : ℝ) ^ i * (k.choose i : ℝ) / ((i : ℝ) + a)) (k + 1)
        rw [sum_range_succ _ (k + 1)] at this
        simpa [Nat.choose_succ_self] using this
      rw [e2]; ring
    rw [split, ih a ha, ih (a + 1) (by omega)]
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    have e1 : b + 1 - 1 = b := by omega
    have e2 : b + 1 + 1 - 1 = b + 1 := by omega
    have e3 : b + 1 + 1 + k = (b + 1 + k) + 1 := by omega
    have e4 : b + 1 + (k + 1) = (b + 1 + k) + 1 := by omega
    rw [e1, e2, e3, e4, Nat.factorial_succ (b + 1 + k), Nat.factorial_succ b,
      Nat.factorial_succ k]
    have h1 : ((b + 1 + k).factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

lemma vander (n : ℕ) : ∀ i m : ℕ,
    ∑ x ∈ range (n + 1), x.choose i * (n - x).choose m = (n + 1).choose (i + m + 1) := by
  induction n with
  | zero =>
    intro i m
    rcases i with _ | i <;> rcases m with _ | m <;> simp [Nat.choose_eq_zero_of_lt]
  | succ n ih =>
    intro i m
    rcases m with _ | m
    · simp only [Nat.choose_zero_right, mul_one, add_zero]
      rw [range_eq_Ico, ← Nat.sum_Icc_choose (n + 1) i]
      symm
      apply sum_subset
      · intro x hx; simp only [mem_Icc, mem_Ico] at hx ⊢; omega
      · intro x hx hx'
        simp only [mem_Icc, mem_Ico, not_and] at hx hx'
        exact Nat.choose_eq_zero_of_lt (by omega)
    · rw [sum_range_succ]
      simp only [Nat.sub_self, Nat.choose_zero_succ, mul_zero, add_zero]
      have e : ∑ x ∈ range (n + 1), x.choose i * (n + 1 - x).choose (m + 1)
          = ∑ x ∈ range (n + 1), (x.choose i * (n - x).choose m
              + x.choose i * (n - x).choose (m + 1)) := by
        refine sum_congr rfl (fun x hx => ?_)
        have hx' : x ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hx)
        rw [Nat.succ_sub hx', Nat.choose_succ_succ, mul_add]
      rw [e, sum_add_distrib, ih i m, ih i (m + 1)]
      have : i + (m + 1) + 1 = (i + m + 1) + 1 := by omega
      rw [this, Nat.choose_succ_succ (n + 1) (i + m + 1)]

noncomputable def coef (d k i : ℕ) : ℝ :=
  (-1) ^ i * (k.choose i : ℝ) * ((k + i).choose i : ℝ) / (d.descFactorial i : ℝ)

noncomputable def tp (d k : ℕ) : ℝ[X] := ∑ i ∈ range (k + 1), C (coef d k i) * descPochhammer ℝ i

noncomputable def ep (d m : ℕ) : ℝ[X] := (descPochhammer ℝ m).comp (C (d : ℝ) - X)

lemma descP_eval (n i : ℕ) : (descPochhammer ℝ i).eval (n : ℝ) = (n.descFactorial i : ℝ) := by
  rw [descPochhammer_eval_eq_descFactorial]

lemma tp_eval (d k x : ℕ) :
    (tp d k).eval (x : ℝ) = ∑ i ∈ range (k + 1), coef d k i * (i.factorial * x.choose i : ℕ) := by
  unfold tp
  rw [eval_finsetSum]
  refine sum_congr rfl (fun i _ => ?_)
  rw [eval_mul, eval_C, descP_eval, Nat.descFactorial_eq_factorial_mul_choose]

lemma ep_eval (d m x : ℕ) (hx : x ≤ d) :
    (ep d m).eval (x : ℝ) = (m.factorial * (d - x).choose m : ℕ) := by
  unfold ep
  rw [eval_comp, eval_sub, eval_C, eval_X, ← Nat.cast_sub hx, descP_eval,
    Nat.descFactorial_eq_factorial_mul_choose]

/-- the pairing of `tp d k` with `ep d m`, reduced to a single alternating sum. -/
lemma pair_eq (d k m : ℕ) (hkd : k ≤ d) (hmk : m ≤ k) :
    ∑ x ∈ range (d + 1), (tp d k).eval (x : ℝ) * (ep d m).eval (x : ℝ)
      = ∑ i ∈ range (k + 1), (-1 : ℝ) ^ i * (k.choose i : ℝ) *
          (((d + 1 : ℕ) : ℝ) * (m.factorial : ℝ) / (k.factorial : ℝ)
            * (((k + i).factorial : ℝ) / ((i + m + 1).factorial : ℝ))
            * ((d - i).descFactorial m : ℝ)) := by
  have e1 : ∀ x ∈ range (d + 1), (tp d k).eval (x : ℝ) * (ep d m).eval (x : ℝ)
      = ∑ i ∈ range (k + 1), coef d k i * (i.factorial : ℝ) * (m.factorial : ℝ)
          * ((x.choose i * (d - x).choose m : ℕ) : ℝ) := by
    intro x hx
    rw [tp_eval, ep_eval d m x (Nat.lt_succ_iff.mp (mem_range.mp hx)), sum_mul]
    refine sum_congr rfl (fun i _ => ?_)
    push_cast; ring
  rw [sum_congr rfl e1, sum_comm]
  refine sum_congr rfl (fun i hi => ?_)
  have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hid : i ≤ d := hik.trans hkd
  rw [← mul_sum, ← Nat.cast_sum, vander]
  unfold coef
  have hD : (d.descFactorial i : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hid).ne'
  -- key natural-number identity
  have key : (k + i).choose i * i.factorial * (d + 1).choose (i + m + 1) * k.factorial
        * (i + m + 1).factorial
      = (d + 1) * (k + i).factorial * (d - i).descFactorial m * d.descFactorial i := by
    have a1 : (k + i).choose i * i.factorial * k.factorial = (k + i).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left i k)
      simpa using this
    have a2 : (d + 1).choose (i + m + 1) * (i + m + 1).factorial
        = (d + 1).descFactorial (i + m + 1) := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
    have a3 : (d + 1).descFactorial (i + m + 1)
        = (d + 1) * (d.descFactorial i * (d - i).descFactorial m) := by
      rw [Nat.succ_descFactorial_succ, add_comm i m,
        ← Nat.descFactorial_mul_descFactorial (Nat.le_add_left i m)]
      rw [Nat.add_sub_cancel, mul_comm ((d - i).descFactorial m)]
    calc _ = ((k + i).choose i * i.factorial * k.factorial)
            * ((d + 1).choose (i + m + 1) * (i + m + 1).factorial) := by ring
      _ = _ := by rw [a1, a2, a3]; ring
  have keyR := congrArg (fun n : ℕ => (n : ℝ)) key
  push_cast at keyR
  have h1 : (k.factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((i + m + 1).factorial : ℝ) ≠ 0 := by positivity
  field_simp
  rw [Nat.cast_add d 1, Nat.cast_one]; linear_combination (k.choose i : ℝ) * keyR

lemma ortho_ep (d k m : ℕ) (hkd : k ≤ d) (hmk : m < k) :
    ∑ x ∈ range (d + 1), (tp d k).eval (x : ℝ) * (ep d m).eval (x : ℝ) = 0 := by
  rw [pair_eq d k m hkd hmk.le]
  set P : ℝ[X] := C (((d + 1 : ℕ) : ℝ) * (m.factorial : ℝ) / (k.factorial : ℝ))
    * (ascPochhammer ℝ (k - m - 1)).comp (X + C ((m : ℝ) + 2))
    * (descPochhammer ℝ m).comp (C (d : ℝ) - X) with hP
  have hdeg : P.natDegree < k := by
    have h1 : ((ascPochhammer ℝ (k - m - 1)).comp (X + C ((m : ℝ) + 2))).natDegree ≤ k - m - 1 := by
      rw [natDegree_comp, natDegree_X_add_C, mul_one, ascPochhammer_natDegree]
    have h2 : ((descPochhammer ℝ m).comp (C (d : ℝ) - X)).natDegree ≤ m := by
      refine natDegree_comp_le.trans ?_
      rw [descPochhammer_natDegree]
      have : (C (d : ℝ) - X).natDegree ≤ 1 :=
        (natDegree_sub_le _ _).trans (by simp)
      calc m * (C (d : ℝ) - X).natDegree ≤ m * 1 := Nat.mul_le_mul_left _ this
        _ = m := mul_one m
    have h3 : P.natDegree ≤ (k - m - 1) + m := by
      rw [hP]
      refine natDegree_mul_le.trans (add_le_add ?_ h2)
      exact (natDegree_C_mul_le _ _).trans h1
    omega
  rw [← alt_sum_poly k P hdeg]
  refine sum_congr rfl (fun i hi => ?_)
  have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hid : i ≤ d := hik.trans hkd
  congr 1
  rw [hP, eval_mul, eval_mul, eval_C, eval_comp, eval_comp]
  simp only [eval_add, eval_X, eval_C, eval_sub]
  rw [← Nat.cast_sub hid, descP_eval]
  have : (ascPochhammer ℝ (k - m - 1)).eval ((i : ℝ) + ((m : ℝ) + 2))
      = ((k + i).factorial : ℝ) / ((i + m + 1).factorial : ℝ) := by
    have e : (i : ℝ) + ((m : ℝ) + 2) = ((i + m + 1 + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [e, eq_div_iff (by positivity), ← ascPochhammer_eval_cast, ascPochhammer_nat_eq_ascFactorial]
    have := Nat.factorial_mul_ascFactorial (i + m + 1) (k - m - 1)
    have e2 : i + m + 1 + (k - m - 1) = k + i := by omega
    rw [e2] at this
    rw [mul_comm]
    exact_mod_cast this
  rw [this]

lemma ep_natDegree (d m : ℕ) : (ep d m).natDegree = m := by
  unfold ep
  have : (C (d : ℝ) - X).natDegree = 1 := by
    rw [← neg_sub, natDegree_neg, natDegree_X_sub_C]
  rw [natDegree_comp, descPochhammer_natDegree, this, mul_one]

lemma ep_lc (d m : ℕ) : (ep d m).leadingCoeff = (-1) ^ m := by
  unfold ep
  have h1 : (C (d : ℝ) - X).natDegree = 1 := by
    rw [← neg_sub, natDegree_neg, natDegree_X_sub_C]
  rw [leadingCoeff_comp (by rw [h1]; exact one_ne_zero), (monic_descPochhammer ℝ m).leadingCoeff,
    descPochhammer_natDegree, one_mul]
  have : (C (d : ℝ) - X).leadingCoeff = -1 := by
    rw [← neg_sub, leadingCoeff_neg, (monic_X_sub_C _).leadingCoeff]
  rw [this]

/-- a polynomial of degree `≤ n` minus its leading part along `ep d n` has degree `< n`. -/
lemma sub_ep (d n : ℕ) (p : ℝ[X]) (hp : p.natDegree ≤ n) (hn : 0 < n) :
    (p - C (p.coeff n * (-1) ^ n) * ep d n).natDegree < n := by
  have hle : (p - C (p.coeff n * (-1) ^ n) * ep d n).natDegree ≤ n :=
    (natDegree_sub_le _ _).trans (max_le hp
      ((natDegree_C_mul_le _ _).trans (ep_natDegree d n).le))
  have hc : (p - C (p.coeff n * (-1) ^ n) * ep d n).coeff n = 0 := by
    have : (ep d n).coeff n = (-1) ^ n := by
      have := ep_lc d n
      rwa [leadingCoeff, ep_natDegree] at this
    rw [coeff_sub, coeff_C_mul, this, mul_assoc, ← mul_pow]
    simp
  rcases lt_or_eq_of_le hle with h | h
  · exact h
  · exfalso
    have h0 : p - C (p.coeff n * (-1) ^ n) * ep d n ≠ 0 := by
      intro h0; rw [h0, natDegree_zero] at h; omega
    exact (leadingCoeff_ne_zero.mpr h0) (by rw [leadingCoeff, h]; exact hc)

lemma ortho (d k : ℕ) (hkd : k ≤ d) : ∀ n, n < k → ∀ p : ℝ[X], p.natDegree ≤ n →
    ∑ x ∈ range (d + 1), (tp d k).eval (x : ℝ) * p.eval (x : ℝ) = 0 := by
  intro n
  induction n with
  | zero =>
    intro hk p hp
    have hp' : p = C (p.coeff 0) := eq_C_of_natDegree_le_zero hp
    have e : p = C (p.coeff 0) * ep d 0 := by
      have : ep d 0 = 1 := by simp [ep]
      rw [this, mul_one]; exact hp'
    rw [e]
    simp only [eval_mul, eval_C, mul_left_comm _ (p.coeff 0), ← mul_sum]
    rw [ortho_ep d k 0 hkd hk, mul_zero]
  | succ n ih =>
    intro hk p hp
    set c := p.coeff (n + 1) * (-1) ^ (n + 1) with hc
    have hr := sub_ep d (n + 1) p hp (Nat.succ_pos n)
    rw [← hc] at hr
    have h1 := ih (by omega) (p - C c * ep d (n + 1)) (by omega)
    have e : ∑ x ∈ range (d + 1), (tp d k).eval (x : ℝ) * p.eval (x : ℝ)
        = ∑ x ∈ range (d + 1), (tp d k).eval (x : ℝ) * (p - C c * ep d (n + 1)).eval (x : ℝ)
          + c * ∑ x ∈ range (d + 1), (tp d k).eval (x : ℝ) * (ep d (n + 1)).eval (x : ℝ) := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl (fun x _ => ?_)
      rw [eval_sub, eval_mul, eval_C]; ring
    rw [e, h1, ortho_ep d k (n + 1) hkd hk, mul_zero, add_zero]

lemma tp_natDegree_le (d k : ℕ) : (tp d k).natDegree ≤ k := by
  unfold tp
  refine natDegree_sum_le_of_forall_le _ _ (fun i hi => ?_)
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [descPochhammer_natDegree]
  exact Nat.lt_succ_iff.mp (mem_range.mp hi)

lemma tp_coeff_top (d k : ℕ) : (tp d k).coeff k = coef d k k := by
  unfold tp
  rw [finsetSum_coeff, sum_range_succ, sum_eq_zero, zero_add]
  · have : (descPochhammer ℝ k).coeff k = 1 := by
      have := (monic_descPochhammer ℝ k).leadingCoeff
      rwa [leadingCoeff, descPochhammer_natDegree] at this
    rw [coeff_C_mul, this, mul_one]
  · intro i hi
    rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt, mul_zero]
    rw [descPochhammer_natDegree]; exact mem_range.mp hi

noncomputable def nrm (d k : ℕ) : ℝ :=
  ((d + k + 1).factorial : ℝ) * ((d - k).factorial : ℝ)
    / (((2 * k + 1 : ℕ) : ℝ) * (d.factorial : ℝ) ^ 2)

lemma pair_top (d k : ℕ) (hkd : k ≤ d) :
    ∑ x ∈ range (d + 1), (tp d k).eval (x : ℝ) * (ep d k).eval (x : ℝ)
      = ((d + 1 : ℕ) : ℝ) * ((d + k + 1).descFactorial k : ℝ)
          * ((k.factorial : ℝ) * (k.factorial : ℝ) / ((2 * k + 1).factorial : ℝ)) := by
  rw [pair_eq d k k hkd le_rfl]
  set f : ℝ[X] := (descPochhammer ℝ k).comp (C (d : ℝ) - X) with hf
  set a : ℝ := -(((k + 1 : ℕ) : ℝ)) with ha
  have hfa : f.eval a = ((d + k + 1).descFactorial k : ℝ) := by
    rw [hf, eval_comp, eval_sub, eval_C, eval_X, ← descP_eval]
    congr 1; rw [ha]; push_cast; ring
  obtain ⟨g, hg⟩ : (X - C a) ∣ (f - C (f.eval a)) := by
    rw [dvd_iff_isRoot]; simp [IsRoot]
  have hfd : f.natDegree = k := ep_natDegree d k
  have hgd : g = 0 ∨ g.natDegree < k := by
    by_cases h0 : g = 0
    · exact Or.inl h0
    right
    have h1 := congrArg natDegree hg
    rw [natDegree_sub_C, natDegree_mul (X_sub_C_ne_zero a) h0, natDegree_X_sub_C, hfd] at h1
    omega
  have hsum : ∑ i ∈ range (k + 1), (-1 : ℝ) ^ i * (k.choose i : ℝ) * g.eval (i : ℝ) = 0 := by
    rcases hgd with h | h
    · simp [h]
    · exact alt_sum_poly k g h
  have e : ∀ i ∈ range (k + 1), (-1 : ℝ) ^ i * (k.choose i : ℝ) *
        (((d + 1 : ℕ) : ℝ) * (k.factorial : ℝ) / (k.factorial : ℝ)
          * (((k + i).factorial : ℝ) / ((i + k + 1).factorial : ℝ))
          * ((d - i).descFactorial k : ℝ))
      = ((d + 1 : ℕ) : ℝ) * ((-1 : ℝ) ^ i * (k.choose i : ℝ) * g.eval (i : ℝ))
        + ((d + 1 : ℕ) : ℝ) * f.eval a
            * ((-1 : ℝ) ^ i * (k.choose i : ℝ) / ((i : ℝ) + (k + 1 : ℕ))) := by
    intro i hi
    have hid : i ≤ d := (Nat.lt_succ_iff.mp (mem_range.mp hi)).trans hkd
    have hfi : f.eval (i : ℝ) = ((d - i).descFactorial k : ℝ) := by
      rw [hf, eval_comp, eval_sub, eval_C, eval_X, ← Nat.cast_sub hid, descP_eval]
    have hgi := congrArg (fun p : ℝ[X] => p.eval (i : ℝ)) hg
    simp only [eval_sub, eval_C, eval_mul, eval_X] at hgi
    have hden : (i : ℝ) + (k + 1 : ℕ) ≠ 0 := by positivity
    have hfac : ((k + i).factorial : ℝ) / ((i + k + 1).factorial : ℝ)
        = 1 / ((i : ℝ) + (k + 1 : ℕ)) := by
      have e1 : i + k + 1 = (k + i) + 1 := by omega
      rw [e1, Nat.factorial_succ]
      have : ((k + i).factorial : ℝ) ≠ 0 := by positivity
      have e2 : (((k + i + 1) : ℕ) : ℝ) = (i : ℝ) + (k + 1 : ℕ) := by push_cast; ring
      rw [Nat.cast_mul, e2]; field_simp
    have hk0 : (k.factorial : ℝ) ≠ 0 := by positivity
    have hfi' : ((d - i).descFactorial k : ℝ)
        = ((i : ℝ) + (k + 1 : ℕ)) * g.eval (i : ℝ) + f.eval a := by
      have : (i : ℝ) - a = (i : ℝ) + (k + 1 : ℕ) := by rw [ha]; ring
      rw [this] at hgi
      rw [← hfi]; linarith
    rw [hfac, hfi']
    field_simp
  rw [sum_congr rfl e, sum_add_distrib, ← mul_sum, hsum, mul_zero, zero_add, ← mul_sum,
    beta_sum k (k + 1) (Nat.succ_pos k), hfa]
  have e1 : k + 1 - 1 = k := by omega
  have e2 : k + 1 + k = 2 * k + 1 := by omega
  rw [e1, e2]

lemma norm_tp (d k : ℕ) (hkd : k ≤ d) :
    ∑ x ∈ range (d + 1), (tp d k).eval (x : ℝ) * (tp d k).eval (x : ℝ) = nrm d k := by
  set c : ℝ := coef d k k * (-1) ^ k with hc
  have hsplit : ∑ x ∈ range (d + 1), (tp d k).eval (x : ℝ) * (tp d k).eval (x : ℝ)
      = c * ∑ x ∈ range (d + 1), (tp d k).eval (x : ℝ) * (ep d k).eval (x : ℝ) := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0
      have : tp d 0 = 1 := by simp [tp, coef]
      have e0 : ep d 0 = 1 := by simp [ep]
      have c1 : c = 1 := by simp [hc, coef]
      simp [this, e0, c1]
    have hr := sub_ep d k (tp d k) (tp_natDegree_le d k) h0
    rw [tp_coeff_top, ← hc] at hr
    have h1 := ortho d k hkd (k - 1) (by omega) (tp d k - C c * ep d k) (by omega)
    have e : ∑ x ∈ range (d + 1), (tp d k).eval (x : ℝ) * (tp d k).eval (x : ℝ)
        = ∑ x ∈ range (d + 1), (tp d k).eval (x : ℝ) * (tp d k - C c * ep d k).eval (x : ℝ)
          + c * ∑ x ∈ range (d + 1), (tp d k).eval (x : ℝ) * (ep d k).eval (x : ℝ) := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl (fun x _ => ?_)
      rw [eval_sub, eval_mul, eval_C]; ring
    rw [e, h1, zero_add]
  rw [hsplit, pair_top d k hkd, hc]
  unfold coef nrm
  have s : (-1 : ℝ) ^ k * (-1) ^ k = 1 := by rw [← mul_pow]; simp
  have a1 : (k + k).choose k * k.factorial * k.factorial = (2 * k).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left k k)
    simpa [two_mul] using this
  have a2 : (d - k).factorial * d.descFactorial k = d.factorial :=
    Nat.factorial_mul_descFactorial hkd
  have a3 : (d + 1).factorial * (d + k + 1).descFactorial k = (d + k + 1).factorial := by
    have := Nat.factorial_mul_descFactorial (show k ≤ d + k + 1 by omega)
    have e : d + k + 1 - k = d + 1 := by omega
    rwa [e] at this
  have A1 : ((k + k).choose k : ℝ) * (k.factorial : ℝ) * (k.factorial : ℝ)
      = ((2 * k).factorial : ℝ) := by exact_mod_cast a1
  have A2 : (d.descFactorial k : ℝ) = (d.factorial : ℝ) / ((d - k).factorial : ℝ) := by
    rw [eq_div_iff (by positivity), mul_comm]; exact_mod_cast a2
  have A3 : ((d + k + 1).descFactorial k : ℝ)
      = ((d + k + 1).factorial : ℝ) / ((d + 1).factorial : ℝ) := by
    rw [eq_div_iff (by positivity), mul_comm]; exact_mod_cast a3
  have A4 : ((2 * k + 1).factorial : ℝ) = ((2 * k + 1 : ℕ) : ℝ) * ((2 * k).factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have A5 : ((d + 1).factorial : ℝ) = ((d + 1 : ℕ) : ℝ) * (d.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  rw [Nat.choose_self, A2, A3, A4, A5, ← A1]
  have h1 : ((k + k).choose k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_left k k)).ne'
  have h2 : (k.factorial : ℝ) ≠ 0 := by positivity
  have h3 : (d.factorial : ℝ) ≠ 0 := by positivity
  have h4 : ((d - k).factorial : ℝ) ≠ 0 := by positivity
  have h5 : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h6 : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  generalize ((d + 1 : ℕ) : ℝ) = D at *
  generalize ((2 * k + 1 : ℕ) : ℝ) = K at *
  simp only [Nat.cast_one]
  field_simp
  rw [← pow_mul, pow_mul']
  simp

noncomputable def gg (d τ : ℕ) : ℝ :=
  (d.factorial : ℝ) ^ 2 / (((d + τ + 1).factorial : ℝ) * ((d - τ - 1).factorial : ℝ))

lemma sum_w (d : ℕ) : ∀ τ, τ < d → ∑ k ∈ range (τ + 1), (nrm d k)⁻¹ = 1 - gg d τ := by
  intro τ
  induction τ with
  | zero =>
    intro h
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    have h1 : e + 1 - 0 - 1 = e := by omega
    have h2 : e + 1 - 0 = e + 1 := by omega
    simp only [zero_add, range_one, sum_singleton, nrm, gg, h1, h2, add_zero, mul_zero]
    rw [Nat.factorial_succ (e + 1), Nat.factorial_succ e]
    have : (e.factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  | succ τ ih =>
    intro h
    rw [sum_range_succ, ih (by omega)]
    obtain ⟨e, he⟩ : ∃ e, d = τ + 2 + e := ⟨d - τ - 2, by omega⟩
    have h1 : d - τ - 1 = e + 1 := by omega
    have h2 : d - (τ + 1) - 1 = e := by omega
    have h3 : d - (τ + 1) = e + 1 := by omega
    have h4 : d + (τ + 1) + 1 = (d + τ + 1) + 1 := by omega
    simp only [nrm, gg, h1, h2, h3, h4]
    rw [Nat.factorial_succ (d + τ + 1), Nat.factorial_succ e]
    have a : (e.factorial : ℝ) ≠ 0 := by positivity
    have b : ((d + τ + 1).factorial : ℝ) ≠ 0 := by positivity
    have c : (d.factorial : ℝ) ≠ 0 := by positivity
    have hd : (d : ℝ) = τ + 2 + e := by exact_mod_cast he
    push_cast
    field_simp
    rw [hd]; ring

lemma gg_pos (d τ : ℕ) : 0 < gg d τ := by unfold gg; positivity

lemma gg_le (d : ℕ) : ∀ τ, τ < d → gg d τ ≤ Real.exp (-(((τ : ℝ) + 1) ^ 2) / (3 * d)) := by
  intro τ
  induction τ with
  | zero =>
    intro h
    have hd : (0 : ℝ) < d := by exact_mod_cast h
    have e : gg d 0 = 1 - 1 / ((d : ℝ) + 1) := by
      have := sum_w d 0 h
      simp only [zero_add, range_one, sum_singleton] at this
      have e2 : (nrm d 0)⁻¹ = 1 / ((d : ℝ) + 1) := by
        simp only [nrm, add_zero, mul_zero, zero_add, Nat.sub_zero, Nat.cast_one, one_mul]
        rw [Nat.factorial_succ]
        have : (d.factorial : ℝ) ≠ 0 := by positivity
        push_cast; field_simp
      rw [e2] at this; linarith
    rw [e]
    refine le_trans (Real.one_sub_le_exp_neg _) (Real.exp_le_exp.mpr ?_)
    rw [Nat.cast_zero, zero_add, one_pow, neg_div, neg_le_neg_iff]
    have h1 : (1 : ℝ) ≤ d := by exact_mod_cast h
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  | succ τ ih =>
    intro h
    have hd : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    obtain ⟨e, he⟩ : ∃ e, d = τ + 2 + e := ⟨d - τ - 2, by omega⟩
    have h1 : d - τ - 1 = e + 1 := by omega
    have h2 : d - (τ + 1) - 1 = e := by omega
    have h4 : d + (τ + 1) + 1 = (d + τ + 1) + 1 := by omega
    have hdr : (d : ℝ) = τ + 2 + e := by exact_mod_cast he
    have rec_ : gg d (τ + 1) = gg d τ * (1 - (2 * (τ : ℝ) + 3) / ((d : ℝ) + τ + 2)) := by
      simp only [gg, h1, h2, h4]
      rw [Nat.factorial_succ (d + τ + 1), Nat.factorial_succ e]
      have a : (e.factorial : ℝ) ≠ 0 := by positivity
      have b : ((d + τ + 1).factorial : ℝ) ≠ 0 := by positivity
      have c : (d.factorial : ℝ) ≠ 0 := by positivity
      have p : (d : ℝ) + τ + 2 ≠ 0 := by positivity
      push_cast
      field_simp
      rw [hdr]; ring
    have hfac : 1 - (2 * (τ : ℝ) + 3) / ((d : ℝ) + τ + 2)
        ≤ Real.exp (-(2 * (τ : ℝ) + 3) / (3 * d)) := by
      refine le_trans (Real.one_sub_le_exp_neg _) (Real.exp_le_exp.mpr ?_)
      rw [neg_div, neg_le_neg_iff]
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      have : (τ : ℝ) + 2 ≤ d := by rw [hdr]; have : (0 : ℝ) ≤ e := by positivity
                                   linarith
      linarith
    have hnn : 0 ≤ 1 - (2 * (τ : ℝ) + 3) / ((d : ℝ) + τ + 2) := by
      rw [sub_nonneg, div_le_one (by positivity), hdr]
      have : (0 : ℝ) ≤ e := by positivity
      linarith
    rw [rec_]
    refine le_trans (mul_le_mul (ih (by omega)) hfac hnn (Real.exp_pos _).le) (le_of_eq ?_)
    rw [← Real.exp_add]; congr 1; push_cast; ring

/-- the kernel polynomial -/
noncomputable def kp (d τ : ℕ) : ℝ[X] := ∑ k ∈ range (τ + 1), C (nrm d k)⁻¹ * tp d k

lemma nrm_pos (d k : ℕ) : 0 < nrm d k := by unfold nrm; positivity

lemma kp_eval_zero (d τ : ℕ) : (kp d τ).eval 0 = ∑ k ∈ range (τ + 1), (nrm d k)⁻¹ := by
  unfold kp
  rw [eval_finsetSum]
  refine sum_congr rfl (fun k _ => ?_)
  have : (tp d k).eval 0 = 1 := by
    have := tp_eval d k 0
    rw [Nat.cast_zero] at this
    rw [this, sum_range_succ']
    simp [coef, Nat.choose_zero_succ]
  rw [eval_mul, eval_C, this, mul_one]

lemma kp_sq (d τ : ℕ) (h : τ ≤ d) :
    ∑ x ∈ range (d + 1), (kp d τ).eval (x : ℝ) ^ 2 = ∑ k ∈ range (τ + 1), (nrm d k)⁻¹ := by
  have cross : ∀ j ∈ range (τ + 1), ∀ k ∈ range (τ + 1),
      ∑ x ∈ range (d + 1), (tp d j).eval (x : ℝ) * (tp d k).eval (x : ℝ)
        = if j = k then nrm d k else 0 := by
    intro j hj k hk
    have hjd : j ≤ d := (Nat.lt_succ_iff.mp (mem_range.mp hj)).trans h
    have hkd : k ≤ d := (Nat.lt_succ_iff.mp (mem_range.mp hk)).trans h
    split
    · rename_i e; subst e; exact norm_tp d j hjd
    · rename_i e
      rcases Nat.lt_or_gt_of_ne e with l | l
      · have := ortho d k hkd j l (tp d j) (tp_natDegree_le d j)
        rw [← this]; exact sum_congr rfl (fun x _ => mul_comm _ _)
      · exact ortho d j hjd k l (tp d k) (tp_natDegree_le d k)
  have e : ∀ x : ℕ, (kp d τ).eval (x : ℝ) ^ 2 = ∑ j ∈ range (τ + 1), ∑ k ∈ range (τ + 1),
      (nrm d j)⁻¹ * (nrm d k)⁻¹ * ((tp d j).eval (x : ℝ) * (tp d k).eval (x : ℝ)) := by
    intro x
    unfold kp
    rw [eval_finsetSum, sq, sum_mul_sum]
    refine sum_congr rfl (fun j _ => sum_congr rfl (fun k _ => ?_))
    rw [eval_mul, eval_mul, eval_C, eval_C]; ring
  simp only [e]
  rw [sum_comm]
  refine sum_congr rfl (fun j hj => ?_)
  rw [sum_comm]
  have : ∀ k ∈ range (τ + 1), ∑ x ∈ range (d + 1),
      (nrm d j)⁻¹ * (nrm d k)⁻¹ * ((tp d j).eval (x : ℝ) * (tp d k).eval (x : ℝ))
        = if j = k then (nrm d j)⁻¹ else 0 := by
    intro k hk
    rw [← mul_sum, cross j hj k hk]
    split
    · rename_i h'; subst h'
      have := (nrm_pos d j).ne'
      field_simp
    · rw [mul_zero]
  rw [sum_congr rfl this, sum_ite_eq]
  rw [if_pos hj]

lemma cheb_growth (u : ℝ) (hu : 0 ≤ u) (n : ℕ) :
    1 + (n : ℝ) ^ 2 * u ≤ (Chebyshev.T ℝ (n : ℤ)).eval (1 + u) := by
  have key : ∀ n : ℕ, 1 + (n : ℝ) ^ 2 * u ≤ (Chebyshev.T ℝ (n : ℤ)).eval (1 + u) ∧
      (2 * (n : ℝ) + 1) * u ≤ (Chebyshev.T ℝ ((n : ℤ) + 1)).eval (1 + u)
        - (Chebyshev.T ℝ (n : ℤ)).eval (1 + u) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨h1, h2⟩ := ih
      have h3 : 1 + ((n + 1 : ℕ) : ℝ) ^ 2 * u ≤ (Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ)).eval (1 + u) := by
        push_cast at *; nlinarith
      refine ⟨h3, ?_⟩
      have rec_ := Chebyshev.T_add_two ℝ (n : ℤ)
      have e : (((n + 1 : ℕ) : ℤ) + 1) = (n : ℤ) + 2 := by push_cast; ring
      rw [e, rec_]
      have e2 : (((n + 1 : ℕ) : ℤ)) = (n : ℤ) + 1 := by push_cast; ring
      rw [e2] at h3 ⊢
      simp only [eval_sub, eval_mul, eval_ofNat, eval_X]
      have h4 : 1 ≤ (Chebyshev.T ℝ ((n : ℤ) + 1)).eval (1 + u) := by
        have : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * u := by positivity
        linarith
      have h5 : u ≤ u * (Chebyshev.T ℝ ((n : ℤ) + 1)).eval (1 + u) :=
        le_mul_of_one_le_right hu h4
      push_cast
      nlinarith
  exact (key n).1

end EuclidDiamStream.Dev.L38

namespace EuclidDiamStream

open Dev.L38 Finset Polynomial

theorem chk_lemma_3_8 :
    ∃ κ : ℝ, 0 < κ ∧ ∀ d τ : ℕ, τ ≤ d →
      ∃ q : Polynomial ℝ, q.natDegree ≤ τ ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ d → |q.eval (j : ℝ)| ≤ 1) ∧
        Real.exp (κ * (τ : ℝ) ^ 2 / (d : ℝ)) ≤ q.eval 0 := by
  refine ⟨1 / 12, by norm_num, fun d τ hτd => ?_⟩
  rcases Nat.eq_zero_or_pos τ with h0 | hτ0
  · subst h0
    exact ⟨1, by simp, by simp, by simp⟩
  have hd0 : 0 < d := by omega
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd0
  set t : ℝ := (τ : ℝ) ^ 2 / d with ht
  have ht0 : 0 ≤ t := by positivity
  have hexp : 1 / 12 * (τ : ℝ) ^ 2 / (d : ℝ) = t / 12 := by rw [ht]; ring
  rw [hexp]
  rcases lt_or_eq_of_le hτd with hlt | heq
  swap
  · set P : ℝ[X] := ∏ j ∈ Finset.Icc 1 d, (1 - C ((j : ℝ)⁻¹) * X) with hP
    refine ⟨C (Real.exp (t / 12)) * P, ?_, ?_, ?_⟩
    · refine (natDegree_C_mul_le _ _).trans ?_
      refine (natDegree_prod_le _ _).trans ?_
      have : ∀ j ∈ Finset.Icc 1 d, (1 - C ((j : ℝ)⁻¹) * X).natDegree ≤ 1 := by
        intro j _
        refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
        exact (natDegree_C_mul_le _ _).trans natDegree_X_le
      refine (sum_le_sum this).trans ?_
      simp [heq]
    · intro j hj1 hjd
      have : P.eval (j : ℝ) = 0 := by
        rw [hP, eval_prod]
        refine prod_eq_zero (Finset.mem_Icc.mpr ⟨hj1, hjd⟩) ?_
        have : (j : ℝ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
        simp [this]
      simp [this]
    · have : P.eval 0 = 1 := by rw [hP, eval_prod]; simp
      rw [eval_mul, eval_C, this, mul_one]
  by_cases hbig : 12 ≤ t
  · set h : ℝ := ∑ k ∈ range (τ + 1), (nrm d k)⁻¹ with hh
    set g : ℝ := gg d τ with hg
    have hhg : h = 1 - g := sum_w d τ hlt
    have hg0 : 0 < g := gg_pos d τ
    have hgle : g ≤ Real.exp (-t / 3) := by
      refine (gg_le d τ hlt).trans (Real.exp_le_exp.mpr ?_)
      have e : -t / 3 = -((τ : ℝ) ^ 2) / (3 * d) := by rw [ht]; ring
      rw [e]
      refine div_le_div_of_nonneg_right (neg_le_neg ?_) (by positivity)
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hghalf : g ≤ 1 / 2 := by
      refine hgle.trans ?_
      have h1 : Real.exp (-t / 3) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
      have h2 := Real.exp_neg_one_lt_half
      linarith
    have hh0 : 0 < h := by linarith
    have hhg0 : 0 < h * g := mul_pos hh0 hg0
    set s : ℝ := Real.sqrt (h * g) with hs
    have hs0 : 0 < s := Real.sqrt_pos.mpr hhg0
    have hss : s ^ 2 = h * g := Real.sq_sqrt hhg0.le
    refine ⟨C s⁻¹ * kp d τ, ?_, ?_, ?_⟩
    · refine (natDegree_C_mul_le _ _).trans ?_
      unfold kp
      refine natDegree_sum_le_of_forall_le _ _ (fun k hk => ?_)
      exact (natDegree_C_mul_le _ _).trans ((tp_natDegree_le d k).trans
        (Nat.lt_succ_iff.mp (mem_range.mp hk)))
    · intro j hj1 hjd
      have hsq := kp_sq d τ hτd
      rw [← hh, sum_range_succ'] at hsq
      rw [Nat.cast_zero, kp_eval_zero, ← hh] at hsq
      have hle : (kp d τ).eval (j : ℝ) ^ 2 ≤ s ^ 2 := by
        have h1 : (kp d τ).eval (((j - 1) + 1 : ℕ) : ℝ) ^ 2
            ≤ ∑ x ∈ range d, (kp d τ).eval ((x + 1 : ℕ) : ℝ) ^ 2 :=
          single_le_sum (f := fun x => (kp d τ).eval ((x + 1 : ℕ) : ℝ) ^ 2)
            (fun _ _ => sq_nonneg _) (mem_range.mpr (by omega))
        rw [Nat.sub_add_cancel hj1] at h1
        rw [hss]
        have : h * g = h - h ^ 2 := by rw [show g = 1 - h by linarith]; ring
        rw [this]; linarith
      rw [eval_mul, eval_C, abs_mul, abs_of_pos (inv_pos.mpr hs0), inv_mul_le_iff₀ hs0, mul_one]
      exact abs_le_of_sq_le_sq hle hs0.le
    · rw [eval_mul, eval_C, kp_eval_zero, ← hh, inv_mul_eq_div, le_div_iff₀ hs0]
      refine le_of_pow_le_pow_left₀ two_ne_zero hh0.le ?_
      rw [mul_pow, hss]
      have h1 : Real.exp (t / 12) ^ 2 = Real.exp (t / 6) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [h1, sq]
      have h2 : Real.exp (t / 6) * g ≤ h := by
        have h3 : Real.exp (t / 6) * g ≤ Real.exp (-1) := by
          refine (mul_le_mul_of_nonneg_left hgle (Real.exp_pos _).le).trans ?_
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
        have h4 := Real.exp_neg_one_lt_half
        linarith
      calc Real.exp (t / 6) * (h * g) = h * (Real.exp (t / 6) * g) := by ring
        _ ≤ h * h := mul_le_mul_of_nonneg_left h2 hh0.le
  · have hd2 : 2 ≤ d := by omega
    have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd2
      linarith
    set L : ℝ[X] := C (((d : ℝ) + 1) / ((d : ℝ) - 1)) - C (2 / ((d : ℝ) - 1)) * X with hL
    have hLe : ∀ x : ℝ, L.eval x = ((d : ℝ) + 1 - 2 * x) / ((d : ℝ) - 1) := by
      intro x
      rw [hL, eval_sub, eval_mul, eval_C, eval_C, eval_X]; ring
    refine ⟨(Chebyshev.T ℝ (τ : ℤ)).comp L, ?_, ?_, ?_⟩
    · refine natDegree_comp_le.trans ?_
      rw [Chebyshev.natDegree_T, Int.natAbs_natCast]
      have : L.natDegree ≤ 1 := by
        rw [hL]
        refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
        exact (natDegree_C_mul_le _ _).trans natDegree_X_le
      calc τ * L.natDegree ≤ τ * 1 := Nat.mul_le_mul_left _ this
        _ = τ := mul_one _
    · intro j hj1 hjd
      rw [eval_comp]
      apply Chebyshev.abs_eval_T_real_le_one
      have a : (1 : ℝ) ≤ j := by exact_mod_cast hj1
      have b : (j : ℝ) ≤ d := by exact_mod_cast hjd
      rw [hLe, abs_div, abs_of_pos hd1, div_le_one hd1, abs_le]
      constructor <;> linarith
    · rw [eval_comp, hLe]
      have e : ((d : ℝ) + 1 - 2 * 0) / ((d : ℝ) - 1) = 1 + 2 / ((d : ℝ) - 1) := by
        field_simp; ring
      rw [e]
      refine le_trans ?_ (cheb_growth _ (by positivity) τ)
      have h1 : 2 * t ≤ (τ : ℝ) ^ 2 * (2 / ((d : ℝ) - 1)) := by
        have : 2 / (d : ℝ) ≤ 2 / ((d : ℝ) - 1) :=
          div_le_div_of_nonneg_left (by norm_num) hd1 (by linarith)
        have e : 2 * t = (τ : ℝ) ^ 2 * (2 / (d : ℝ)) := by rw [ht]; ring
        rw [e]
        exact mul_le_mul_of_nonneg_left this (by positivity)
      have y1 : t / 12 ≤ 1 := by
        have := not_le.mp hbig
        linarith
      have y0 : 0 ≤ t / 12 := by positivity
      have h2 := Real.abs_exp_sub_one_le (x := t / 12) (by rwa [abs_of_nonneg y0])
      rw [abs_of_nonneg y0] at h2
      have h3 := (le_abs_self _).trans h2
      linarith

end EuclidDiamStream
end

theorem solution : type_of% @EuclidDiamStream.chk_lemma_3_8 := @EuclidDiamStream.chk_lemma_3_8
