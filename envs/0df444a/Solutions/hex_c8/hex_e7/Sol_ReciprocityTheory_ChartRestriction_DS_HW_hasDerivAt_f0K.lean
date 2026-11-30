-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.HW.hasDerivAt_f0K
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:27:39.10776+00:00
-- url     : https://prove2.me/submissions/3d20a6da-54bb-4cae-96dd-81d948fdbd8e

import Definitions.hex_47.hex_79.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ModelDer
import Definitions.hex_28.hex_17.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_InhabA
import Definitions.hex_91.hex_e2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ModelFun
import Theorems.hex_98.hex_43.Thm_ReciprocityTheory_ChartRestriction_DS_HW_differentiable_highest_weight_fn
import Theorems.hex_7b.hex_11.Thm_ReciprocityTheory_ChartRestriction_DS_HW_hwmf_hasDerivAt_A
import Theorems.hex_fa.hex_d0.Thm_ReciprocityTheory_ChartRestriction_DS_HW_kcurve_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HW
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace ReciprocityTheory.ChartRestriction.DS.HW
theorem _root_.solution (ε : Fin n → Bool) (m : Fin n → ℤ) {X : Matrix (Fin n) (Fin n) ℂ} (hX : inK ε X)
    (x : KG ε) :
    HasDerivAt (fun t : ℝ => f0K ε m (x * kcurve ε X t)) (fderiv ℂ (f0 ε m) (toMK x) (toMK x * X)) 0 := by
  have hspec := (kcurve_spec ε hX).2.1
  have hmul : ∀ a b : KG ε, toMK (a * b) = toMK a * toMK b := by
    intro a b
    first
      | exact toMK_mul a b
      | (simp [toMK, toM]; done)
      | (simp only [toMK]; exact map_mul _ _ _)
      | (simp only [toMK, toM]; rfl)
  have hfun : (fun t : ℝ => f0K ε m (x * kcurve ε X t)) =
      fun t : ℝ => f0 ε m (toMK x * NormedSpace.exp ((t : ℂ) • X)) := by
    funext t
    show f0 ε m (toMK (x * kcurve ε X t)) = _
    rw [hmul, hspec t]
  rw [hfun]
  have hd : HasFDerivAt (f0 ε m) (fderiv ℂ (f0 ε m) (toMK x))
      (toMK x * NormedSpace.exp (((0 : ℝ) : ℂ) • X)) := by
    rw [Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero, Matrix.mul_one]
    exact (differentiable_highest_weight_fn ε m (toMK x)).hasFDerivAt
  exact (hd.restrictScalars ℝ).comp_hasDerivAt (0 : ℝ) (hwmf_hasDerivAt_A X (toMK x))
end ReciprocityTheory.ChartRestriction.DS.HW
