-- Prove2me | solution 1 for LindbladShallow.lemma_4_10
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:44:45.241751+00:00
-- url     : https://prove2.me/submissions/7db83ee0-2f8e-477a-857e-66bf6d401f2d

import Mathlib
import Definitions.hex_8b.hex_9f.Def_LindbladShallow_smoothCoeff

open Polynomial

open LindbladShallow
private lemma ls410_natDegree_p : pPoly.natDegree ≤ 4 := by
  unfold pPoly
  refine (natDegree_C_mul_le _ _).trans ?_
  refine (natDegree_add_le _ _).trans ?_
  simp

private lemma ls410_natDegree (q : ℕ) : (pPoly ^ q).natDegree ≤ 4 * q := by
  refine (natDegree_pow_le).trans ?_
  have := ls410_natDegree_p
  nlinarith

private lemma ls410_eval0 : pPoly.eval 0 = 0 := by
  simp [pPoly]

private lemma ls410_eval1 : pPoly.eval 1 = 1 := by
  simp [pPoly]
  norm_num

private lemma ls410_c0 (q : ℕ) (hq : 1 ≤ q) : cCoef q 0 = 0 := by
  unfold cCoef
  rw [coeff_zero_eq_eval_zero, eval_pow, ls410_eval0]
  exact zero_pow (by omega)

private lemma ls410_cbig (q k : ℕ) (hk : 4 * q < k) : cCoef q k = 0 := by
  unfold cCoef
  exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (ls410_natDegree q) hk)

/-- `p^q = Σ_{k < n} c_k X^k` for every `n > 4q`. -/
private lemma ls410_sum_repr (q n : ℕ) (hn : 4 * q < n) :
    pPoly ^ q = ∑ k ∈ Finset.range n, C (cCoef q k) * X ^ k := by
  conv_lhs => rw [as_sum_range' (pPoly ^ q) n (lt_of_le_of_lt (ls410_natDegree q) hn)]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [← C_mul_X_pow_eq_monomial]
  rfl

private lemma ls410_sum_coef (q n : ℕ) (hn : 4 * q < n) :
    ∑ k ∈ Finset.range n, cCoef q k = 1 := by
  have h := congrArg (Polynomial.eval 1) (ls410_sum_repr q n hn)
  rw [eval_pow, ls410_eval1, one_pow, eval_finsetSum] at h
  simp at h
  exact h.symm

/-- Sums over `{1, …, n}` as sums over `range n`. -/
private lemma ls410_Icc {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ N ∈ Finset.Icc 1 n, f N = ∑ k ∈ Finset.range n, f (k + 1) := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.range_eq_Ico]
  rw [show (1 : ℕ) = 0 + 1 from rfl, ← Finset.map_add_right_Ico, Finset.sum_map]
  rfl

private lemma ls410_shift (q : ℕ) (hq : 1 ≤ q) {M : Type*} [AddCommMonoid M] (g : ℕ → M) :
    ∑ N ∈ Finset.Icc 1 (10 * q), (if 6 * q ≤ N then g N else 0) =
      ∑ k ∈ Finset.range (4 * q + 1), g (k + 6 * q) := by
  rw [← Finset.sum_filter]
  have hs : (Finset.Icc 1 (10 * q)).filter (fun N => 6 * q ≤ N) =
      (Finset.range (4 * q + 1)).map (addRightEmbedding (6 * q)) := by
    ext N
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_map, Finset.mem_range,
      addRightEmbedding_apply]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨N - 6 * q, by omega, by omega⟩
    · rintro ⟨a, ha, rfl⟩
      omega
  rw [hs, Finset.sum_map]
  rfl

private lemma ls410_Icc_full (n : ℕ) {M : Type*} [AddCommMonoid M] (g : ℕ → M) (hg : g 0 = 0) :
    ∑ N ∈ Finset.Icc 1 n, g N = ∑ k ∈ Finset.range (n + 1), g k := by
  rw [ls410_Icc, Finset.sum_range_succ', hg, add_zero]

private lemma ls410_g_eval1 (N : ℕ) (hN : 1 ≤ N) : (gPoly N).eval 1 = 1 := by
  have hN0 : (N : ℚ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  simp [gPoly, eval_finsetSum, hN0]

private lemma ls410_nonneg (q k : ℕ) : 0 ≤ cCoef q k := by
  unfold cCoef
  induction q generalizing k with
  | zero =>
    rw [pow_zero, coeff_one]
    split_ifs <;> norm_num
  | succ n ih =>
    rw [pow_succ, coeff_mul]
    apply Finset.sum_nonneg
    intro x _
    apply mul_nonneg (ih _)
    simp only [pPoly, coeff_C_mul, coeff_add, coeff_X_pow]
    split_ifs <;> norm_num

private lemma ls410_moment (q n : ℕ) (hn : 4 * q < n) :
    ∑ k ∈ Finset.range n, (k : ℚ) * cCoef q k = 3 * q := by
  have h1 := derivative_eval (pPoly ^ q) 1
  rw [sum_over_range' (pPoly ^ q) (fun m => by simp) n
    (lt_of_le_of_lt (ls410_natDegree q) hn)] at h1
  have h2 : (derivative (pPoly ^ q)).eval 1 = 3 * q := by
    rw [derivative_pow, eval_mul, eval_mul, eval_C, eval_pow, ls410_eval1, one_pow]
    simp [pPoly]
    norm_num
    ring
  rw [h2] at h1
  rw [h1]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp [cCoef]
  ring

/-- **Lemma 4.10** (Smoothed coefficients; arXiv:2610.05362, held version sha256 8f4637ef…,
p.34). Let `q ≥ 1`, `p(z) := (z² + z⁴)/2`, `p(z)^q = Σ_k c_k z^k` (absent coefficients zero), and
`λ_N := (N/(6q))(c_{N−6q} − c_N)` for `1 ≤ N ≤ 10q`. Then
`Σ_N λ_N g_N(z) = p(z)^q g_{6q}(z)`, `Σ_N λ_N = 1` and `Σ_N |λ_N| = 2` (28), sums over
`1 ≤ N ≤ 10q`, with `g_N(z) = (1/N) Σ_{j<N} z^j`.

**Formalization Note** The first identity is an identity of polynomials over `ℚ`. -/
theorem solution (q : ℕ) (hq : 1 ≤ q) :
    ∑ N ∈ Finset.Icc 1 (10 * q), C (lamN q N) * gPoly N = pPoly ^ q * gPoly (6 * q) ∧
      ∑ N ∈ Finset.Icc 1 (10 * q), lamN q N = 1 ∧
      ∑ N ∈ Finset.Icc 1 (10 * q), |lamN q N| = 2 := by
  set P := pPoly ^ q with hPdef
  set c' : ℕ → ℚ := fun N => if 6 * q ≤ N then cCoef q (N - 6 * q) else 0 with hc'
  have hlam : ∀ N, lamN q N = (N : ℚ) / (6 * q) * (c' N - cCoef q N) := fun N => rfl
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  -- the four sums
  have hA : ∑ N ∈ Finset.Icc 1 (10 * q), C (c' N) * X ^ N = P * X ^ (6 * q) := by
    have : ∀ N, C (c' N) * X ^ N =
        if 6 * q ≤ N then C (cCoef q (N - 6 * q)) * X ^ N else 0 := by
      intro N
      simp only [hc']
      split_ifs <;> simp
    simp only [this]
    rw [ls410_shift q hq]
    simp only [Nat.add_sub_cancel, pow_add]
    rw [hPdef, ls410_sum_repr q (4 * q + 1) (by omega), Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    ring
  have hC : ∑ N ∈ Finset.Icc 1 (10 * q), C (c' N) = C 1 := by
    have : ∀ N, C (c' N) = if 6 * q ≤ N then C (cCoef q (N - 6 * q)) else 0 := by
      intro N
      simp only [hc']
      split_ifs <;> simp
    simp only [this]
    rw [ls410_shift q hq]
    simp only [Nat.add_sub_cancel]
    rw [← map_sum, ls410_sum_coef q (4 * q + 1) (by omega)]
  have hB : ∑ N ∈ Finset.Icc 1 (10 * q), C (cCoef q N) * X ^ N = P := by
    rw [ls410_Icc_full (10 * q) (fun N => C (cCoef q N) * X ^ N) (by simp [ls410_c0 q hq]),
      ← ls410_sum_repr q (10 * q + 1) (by omega)]
  have hD : ∑ N ∈ Finset.Icc 1 (10 * q), C (cCoef q N) = C 1 := by
    rw [ls410_Icc_full (10 * q) (fun N => C (cCoef q N)) (by simp [ls410_c0 q hq]),
      ← map_sum, ls410_sum_coef q (10 * q + 1) (by omega)]
  -- the identity of claim 1
  have h1 : ∑ N ∈ Finset.Icc 1 (10 * q), C (lamN q N) * gPoly N = P * gPoly (6 * q) := by
    have hX1 : (X - C (1 : ℚ)) ≠ 0 := X_sub_C_ne_zero 1
    apply mul_right_cancel₀ hX1
    have hg : ∀ N : ℕ, gPoly N * (X - C 1) = C (1 / (N : ℚ)) * (X ^ N - 1) := by
      intro N
      rw [gPoly, mul_assoc, map_one, geom_sum_mul]
    rw [Finset.sum_mul, mul_assoc, hg]
    have hterm : ∀ N ∈ Finset.Icc 1 (10 * q), C (lamN q N) * gPoly N * (X - C 1) =
        C (1 / (6 * q : ℚ)) * ((C (c' N) - C (cCoef q N)) * (X ^ N - 1)) := by
      intro N hN
      have hN0 : (N : ℚ) ≠ 0 := by
        have := (Finset.mem_Icc.mp hN).1
        exact_mod_cast (show N ≠ 0 by omega)
      rw [mul_assoc, hg, hlam, ← mul_assoc, ← map_mul, ← map_sub, ← mul_assoc, ← map_mul]
      congr 2
      field_simp
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hsplit : ∑ N ∈ Finset.Icc 1 (10 * q), (C (c' N) - C (cCoef q N)) * (X ^ N - 1) =
        (∑ N ∈ Finset.Icc 1 (10 * q), C (c' N) * X ^ N) -
          (∑ N ∈ Finset.Icc 1 (10 * q), C (cCoef q N) * X ^ N) -
          (∑ N ∈ Finset.Icc 1 (10 * q), C (c' N)) +
          (∑ N ∈ Finset.Icc 1 (10 * q), C (cCoef q N)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun N _ => ?_)
      ring
    rw [hsplit, hA, hB, hC, hD]
    push_cast
    ring
  refine ⟨h1, ?_, ?_⟩
  · have h := congrArg (Polynomial.eval 1) h1
    rw [eval_finsetSum, eval_mul, hPdef, eval_pow, ls410_eval1, one_pow,
      ls410_g_eval1 (6 * q) (by omega), mul_one] at h
    rw [← h]
    refine Finset.sum_congr rfl (fun N hN => ?_)
    rw [eval_mul, eval_C, ls410_g_eval1 N (Finset.mem_Icc.mp hN).1, mul_one]
  · have habs : ∀ N ∈ Finset.Icc 1 (10 * q),
        |lamN q N| = (N : ℚ) / (6 * q) * c' N + (N : ℚ) / (6 * q) * cCoef q N := by
      intro N _
      rw [hlam]
      have hpos : 0 ≤ (N : ℚ) / (6 * q) := by positivity
      by_cases h6 : 6 * q ≤ N
      · have hc0 : cCoef q N = 0 := ls410_cbig q N (by omega)
        have hc'0 : 0 ≤ c' N := by
          simp only [hc', if_pos h6]
          exact ls410_nonneg q _
        rw [hc0, sub_zero, mul_zero, add_zero, abs_of_nonneg (mul_nonneg hpos hc'0)]
      · have hc'0 : c' N = 0 := by simp only [hc', if_neg h6]
        rw [hc'0, zero_sub, mul_zero, zero_add, mul_neg, abs_neg,
          abs_of_nonneg (mul_nonneg hpos (ls410_nonneg q N))]
    rw [Finset.sum_congr rfl habs, Finset.sum_add_distrib]
    have e1 : ∑ N ∈ Finset.Icc 1 (10 * q), (N : ℚ) / (6 * q) * c' N =
        (1 / (6 * q)) * ∑ N ∈ Finset.Icc 1 (10 * q), (N : ℚ) * c' N := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun N _ => by ring)
    have e2 : ∑ N ∈ Finset.Icc 1 (10 * q), (N : ℚ) / (6 * q) * cCoef q N =
        (1 / (6 * q)) * ∑ N ∈ Finset.Icc 1 (10 * q), (N : ℚ) * cCoef q N := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun N _ => by ring)
    have s1 : ∑ N ∈ Finset.Icc 1 (10 * q), (N : ℚ) * c' N = 9 * q := by
      have : ∀ N : ℕ, (N : ℚ) * c' N =
          if 6 * q ≤ N then (N : ℚ) * cCoef q (N - 6 * q) else 0 := by
        intro N
        simp only [hc']
        split_ifs <;> simp
      simp only [this]
      rw [ls410_shift q hq]
      simp only [Nat.add_sub_cancel]
      push_cast
      simp only [add_mul, Finset.sum_add_distrib]
      rw [ls410_moment q (4 * q + 1) (by omega), ← Finset.mul_sum,
        ls410_sum_coef q (4 * q + 1) (by omega)]
      ring
    have s2 : ∑ N ∈ Finset.Icc 1 (10 * q), (N : ℚ) * cCoef q N = 3 * q := by
      rw [ls410_Icc_full (10 * q) (fun N => (N : ℚ) * cCoef q N) (by simp)]
      exact ls410_moment q (10 * q + 1) (by omega)
    rw [e1, e2, s1, s2]
    field_simp
    ring

