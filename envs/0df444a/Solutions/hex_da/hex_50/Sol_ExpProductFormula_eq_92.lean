-- Prove2me | solution 1 for ExpProductFormula.eq_92
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T11:58:59.943573+00:00
-- url     : https://prove2.me/submissions/4b7334ca-8208-4006-8db6-bdd002b9805a

import Mathlib
import Definitions.hex_b2.hex_a9.Def_ExpProductFormula_Hyper

set_option autoImplicit false

open NormedSpace ExpProductFormula

section

variable {𝕜 𝔸 : Type*} [RCLike 𝕜] [NormedRing 𝔸] [NormedAlgebra 𝕜 𝔸] [CompleteSpace 𝔸]

private theorem exp_action (f : 𝔸 →L[𝕜] 𝔸 →L[𝕜] 𝔸) (A : 𝔸)
    (hf : ∀ n : ℕ, f (A ^ n) = f A ^ n) : exp (f A) = f (exp A) := by
  have hs := (exp_series_hasSum_exp' (𝕂 := 𝕜) A).mapL f
  simp only [map_smul, hf] at hs
  exact (exp_series_hasSum_exp' (𝕂 := 𝕜) (f A)).unique hs

private theorem exp_lmul (A : 𝔸) :
    exp (lmul 𝕜 A) = lmul 𝕜 (exp A) := by
  apply exp_action (ContinuousLinearMap.mul 𝕜 𝔸) A
  intro n
  induction n with
  | zero => ext X; simp
  | succ n ih =>
    rw [pow_succ, pow_succ, ← ih]
    ext X
    exact mul_assoc _ _ _

private theorem exp_rmul (A : 𝔸) :
    exp (rmul 𝕜 A) = rmul 𝕜 (exp A) := by
  apply exp_action (ContinuousLinearMap.mul 𝕜 𝔸).flip A
  intro n
  induction n with
  | zero => ext X; simp
  | succ n ih =>
    rw [pow_succ, pow_succ', ← ih]
    ext X
    exact (mul_assoc _ _ _).symm

private theorem exp_ad_apply (A X : 𝔸) :
    exp (ad 𝕜 A) X = exp A * (X * exp (-A)) := by
  let : NormedAlgebra ℚ (𝔸 →L[𝕜] 𝔸) := .restrictScalars ℚ 𝕜 _
  have hc : Commute (lmul 𝕜 A) (rmul 𝕜 A) := by
    show lmul 𝕜 A * rmul 𝕜 A = rmul 𝕜 A * lmul 𝕜 A
    ext Y
    exact (mul_assoc A Y A).symm
  have hr : -rmul 𝕜 A = rmul 𝕜 (-A) :=
    (map_neg (ContinuousLinearMap.mul 𝕜 𝔸).flip A).symm
  rw [ad, sub_eq_add_neg, exp_add_of_commute hc.neg_right, hr, exp_lmul, exp_rmul]
  rfl

end

theorem solution {𝕜 𝔸 : Type*} [RCLike 𝕜] [NormedRing 𝔸] [NormedAlgebra 𝕜 𝔸] [CompleteSpace 𝔸]
    (A B Φ : 𝔸) (h : exp A * exp B = exp Φ) :
    exp (ad 𝕜 A) * exp (ad 𝕜 B) = exp (ad 𝕜 Φ) := by
  let : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ 𝕜 𝔸
  have hi : exp (-Φ) = exp (-B) * exp (-A) := by
    rw [← Ring.inverse_exp, ← h, Ring.inverse_mul (.inl (isUnit_exp A)),
      Ring.inverse_exp, Ring.inverse_exp]
  ext X
  change exp (ad 𝕜 A) (exp (ad 𝕜 B) X) = _
  rw [exp_ad_apply, exp_ad_apply, exp_ad_apply, hi, ← h]
  simp only [mul_assoc]
