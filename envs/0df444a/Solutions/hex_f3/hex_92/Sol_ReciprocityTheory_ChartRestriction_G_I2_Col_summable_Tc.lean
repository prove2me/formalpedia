-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.Col.summable_Tc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T12:08:30.741901+00:00
-- url     : https://prove2.me/submissions/65229497-faee-4701-b6f5-53e84c7d13fa

import Definitions.hex_8d.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_UQEqZero
import Definitions.hex_cc.hex_04.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PropAC
import Definitions.hex_f6.hex_e3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_DifferentiableZeroModeLiftOf
import Theorems.hex_a8.hex_90.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_summable_gauss
import Theorems.hex_66.hex_f9.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_Tc_bound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open Complex NumberField
open scoped InnerProductSpace
noncomputable section
open ReciprocityTheory.ChartRestriction.G.I2.Col
variable {E : Type} [Field E] [NumberField E]
variable {X : PT E} {I : Submodule ℤ (Vsp X.dim)} {DF : ℕ} {P : Par X DF} (hI : IsSplit P I)
  {β : EuclideanSpace ℂ (Fin (gB (IR I))) → ℂ} (hP : Ext.PackingCount) (hA : Ext.GaussianTailBound)
  {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ t, ‖β t‖ ^ 2 * Real.exp (-(P.q * Real.pi) * ‖t‖ ^ 2) ≤ B ^ 2)
include hI hP hA hB0 hB
namespace ReciprocityTheory.ChartRestriction.G.I2.Col
theorem _root_.solution (v : Vsp X.dim) : Summable (fun c : Qc X I => Tc X I P.q β c v) := by
  refine Summable.of_norm_bounded ?_ (fun c => Tc_bound hI hP hA hB0 hB ‖v‖ c v le_rfl)
  exact ((summable_gauss hI hP hA (Real.pi / 2) (by linarith [Real.pi_gt_three])).mul_left _).mul_left _
end ReciprocityTheory.ChartRestriction.G.I2.Col
