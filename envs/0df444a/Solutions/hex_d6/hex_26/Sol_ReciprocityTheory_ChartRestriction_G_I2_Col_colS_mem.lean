-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.Col.colS_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T12:12:19.919025+00:00
-- url     : https://prove2.me/submissions/ae543630-424f-4b78-a7c3-313329e60142

import Definitions.hex_8d.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_UQEqZero
import Definitions.hex_cc.hex_04.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PropAC
import Definitions.hex_f6.hex_e3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_DifferentiableZeroModeLiftOf
import Theorems.hex_4a.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_diff_sP
import Theorems.hex_3c.hex_3b.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_sP_shift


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
theorem _root_.solution (hβ : β ∈ (YB hI hP P.q).Sec P.q) : colS X I P.q β ∈ X.Sec P.q 1 := by
  refine ⟨(diff_sP hI hP hA hB0 hB hβ.1).comp (differentiable_apply 0), fun γ hγ v => ?_⟩
  have h := sP_shift hI hP P.q hβ ⟨γ 0, hγ 0⟩ (v 0)
  simp only [colS, Pi.add_apply, Fin.prod_univ_one, HC, Fin.sum_univ_one]
  exact h
end ReciprocityTheory.ChartRestriction.G.I2.Col
