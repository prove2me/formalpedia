-- Prove2me | solution 1 for OptCorrEqEFG.min_norm_zero_critical
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:47:26.645914+00:00
-- url     : https://prove2.me/submissions/2b131a71-6e4c-4cee-8920-9664ed6df533

import Mathlib

open MvPolynomial

namespace OptCorrEqEFG.Crit

theorem hasStrict {k : ℕ} (P : MvPolynomial (Fin k) ℝ) (x : Fin k → ℝ) :
    HasStrictFDerivAt (fun y => eval y P)
      (∑ j, (eval x (pderiv j P)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) j) x := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : (∑ j, (eval x (pderiv j (C a : MvPolynomial (Fin k) ℝ))) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) j) = 0 := by
      simp
    rw [this]
    simpa using hasStrictFDerivAt_const (𝕜 := ℝ) a x
  | add p q hp hq =>
    have h2 : (fun y => eval y (p + q)) = fun y => eval y p + eval y q := by
      funext y; simp
    rw [h2]
    refine (hp.add hq).congr_fderiv ?_
    simp [Finset.sum_add_distrib, add_smul]
  | mul_X p i hp =>
    have hXi : HasStrictFDerivAt (fun y : Fin k → ℝ => y i)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) i) x :=
      hasStrictFDerivAt_apply i x
    have h2 : (fun y => eval y (p * X i)) = fun y => eval y p * y i := by
      funext y; simp
    rw [h2]
    refine (hp.mul hXi).congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.coe_smul',
      Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Derivation.leibniz,
      pderiv_X, map_add, map_mul, eval_X]
    simp only [Pi.single_apply, apply_ite (eval x), map_one, map_zero, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    congr 1
    simp [eq_comm]

end OptCorrEqEFG.Crit

open OptCorrEqEFG.Crit in
theorem solution (k : ℕ) (Q : MvPolynomial (Fin k) ℝ) (x : Fin k → ℝ)
    (hx : MvPolynomial.eval x Q = 0)
    (hmin : ∀ y : Fin k → ℝ, MvPolynomial.eval y Q = 0 → ∑ i, x i ^ 2 ≤ ∑ i, y i ^ 2) :
    ∀ i j, x i * MvPolynomial.eval x (MvPolynomial.pderiv j Q) =
      x j * MvPolynomial.eval x (MvPolynomial.pderiv i Q) := by
  let φ : (Fin k → ℝ) → ℝ := fun y => ∑ i, y i ^ 2
  have hφ : HasStrictFDerivAt φ
      (∑ j, (2 * x j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) j) x := by
    have h := hasStrict (∑ i, (X i : MvPolynomial (Fin k) ℝ) ^ 2) x
    convert h using 1
    · funext y; simp [φ]
    · congr 1; funext j
      congr 1
      simp [map_sum, pderiv_X, Pi.single_apply]
  have hextr : IsLocalExtrOn φ {y | eval y Q = eval x Q} x := by
    refine Or.inl (IsMinOn.localize ?_)
    intro y hy
    exact hmin y (by simpa [hx] using hy)
  obtain ⟨a, b, hab, h0⟩ := hextr.exists_multipliers_of_hasStrictFDerivAt_1d (hasStrict Q x) hφ
  have hcomp : ∀ i, a * eval x (pderiv i Q) + b * (2 * x i) = 0 := by
    intro i
    have := congrArg (fun L => L (Pi.single i 1)) h0
    simpa [Pi.single_apply, Finset.sum_ite_eq'] using this
  intro i j
  by_cases hb : b = 0
  · have ha : a ≠ 0 := by
      intro ha; exact hab (by simp [ha, hb])
    have hi := hcomp i; have hj := hcomp j
    simp only [hb, zero_mul, add_zero, mul_eq_zero, ha, false_or] at hi hj
    rw [hi, hj]; ring
  · have hi := hcomp i; have hj := hcomp j
    have ei : x i = -(a * eval x (pderiv i Q)) / (2 * b) := by field_simp; linarith
    have ej : x j = -(a * eval x (pderiv j Q)) / (2 * b) := by field_simp; linarith
    rw [ei, ej]; ring
