-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.Col.diff_Tm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T11:59:51.319083+00:00
-- url     : https://prove2.me/submissions/5f7f0657-d96f-4266-9168-3985b0e9d938

import Definitions.hex_8d.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_UQEqZero
import Definitions.hex_cc.hex_04.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PropAC
import Definitions.hex_f6.hex_e3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_DifferentiableZeroModeLiftOf
import Theorems.hex_25.hex_cc.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_diff_Hf
import Theorems.hex_e6.hex_f8.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_differentiable_zeroModeLift_of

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
  (q : ℕ) (β : EuclideanSpace ℂ (Fin (gB (IR I))) → ℂ)
include hI
variable {q β}
omit hI
namespace ReciprocityTheory.ChartRestriction.G.I2.Col
theorem _root_.solution (hβd : Differentiable ℂ β) (γ : Vsp X.dim) : Differentiable ℂ (Uh X q γ (F0 I q β)) := by
  unfold Uh Uq
  apply Differentiable.const_mul
  apply Differentiable.mul
  · apply Differentiable.cexp
    exact ((diff_Hf γ).const_mul _).sub_const _
  · exact (differentiable_zeroModeLift_of hβd).comp (differentiable_id.sub_const γ)
end ReciprocityTheory.ChartRestriction.G.I2.Col
