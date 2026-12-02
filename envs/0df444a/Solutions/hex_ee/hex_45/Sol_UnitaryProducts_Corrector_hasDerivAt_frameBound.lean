-- Prove2me | solution 1 for UnitaryProducts.Corrector.hasDerivAt_frameBound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:11:20.704527+00:00
-- url     : https://prove2.me/submissions/a3ed85ed-a122-4168-9437-400cc2a6d865

module
public import Definitions.hex_52.hex_56.Def_UnitaryProducts_Corrector_IntegratedComparison
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Theorems.hex_82.hex_cf.Thm_UnitaryProducts_Corrector_summable_frameBound_majorant
public import Theorems.hex_47.hex_bd.Thm_UnitaryProducts_Corrector_summable_frameLip_majorant
public import Theorems.hex_93.hex_fa.Thm_UnitaryProducts_Corrector_frameCoeff_nonneg


set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator
open Real
noncomputable section
open UnitaryProducts UnitaryProducts.Corrector
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A]
namespace UnitaryProducts.Corrector
theorem _root_.solution {x : ℝ} (hx : |x| < 2 * π) :
    HasDerivAt frameBound (frameLip x) x := by
  let r : ℝ := (|x| + 2 * π) / 2
  have hxr : |x| < r := by dsimp [r]; linarith
  have hr2 : r < 2 * π := by dsimp [r]; linarith
  have hr0 : 0 < r := by dsimp [r]; positivity
  have hmem : ∀ y ∈ Set.Ioo (-r) r, |y| < r := fun y hy ↦ abs_lt.mpr ⟨hy.1, hy.2⟩
  have hframe := hasDerivAt_tsum_of_isPreconnected
    (u := fun n : ℕ ↦ frameCoeff n * n * r ^ (n - 1))
    (g := fun (n : ℕ) (y : ℝ) ↦ frameCoeff n * y ^ n)
    (g' := fun (n : ℕ) (y : ℝ) ↦ frameCoeff n * n * y ^ (n - 1))
    (summable_frameLip_majorant hr0.le hr2) isOpen_Ioo
    (convex_Ioo (-r) r).isPreconnected
    (fun n y _ ↦ ?_) (fun n y hy ↦ ?_) (y₀ := 0) ⟨by linarith, hr0⟩ ?_ (abs_lt.mp hxr)
  · exact hframe
  · exact ((hasDerivAt_pow n y).const_mul (frameCoeff n)).congr_deriv (by ring)
  · simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (frameCoeff_nonneg n),
      abs_pow, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg y) (hmem y hy).le (n - 1))
      (mul_nonneg (frameCoeff_nonneg n) (Nat.cast_nonneg n))
  · exact summable_frameBound_majorant le_rfl (by positivity)
end UnitaryProducts.Corrector
