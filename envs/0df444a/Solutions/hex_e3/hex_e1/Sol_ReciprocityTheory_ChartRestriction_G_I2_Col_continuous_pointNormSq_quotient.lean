-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.Col.continuous_pointNormSq_quotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T12:07:13.41346+00:00
-- url     : https://prove2.me/submissions/fcc3f931-d3dc-4fdd-89de-7a374eda5a75

import Definitions.hex_63.hex_71.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ThresholdGeDimension
import Definitions.hex_d4.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ContinuousPointNormSqQuotient

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open Complex NumberField MeasureTheory
open scoped InnerProductSpace ENNReal Pointwise
noncomputable section
open ReciprocityTheory.ChartRestriction.G.I2.Col
variable {E : Type} [Field E] [NumberField E]
variable {X : PT E} {I : Submodule ℤ (Vsp X.dim)} {DF : ℕ} {P : Par X DF} (hI : IsSplit P I)
  (hP : Ext.PackingCount) (β : EuclideanSpace ℂ (Fin (gB (IR I))) → ℂ)
variable {β} (hβ : β ∈ (YB hI hP P.q).Sec P.q)
include hβ
namespace ReciprocityTheory.ChartRestriction.G.I2.Col
theorem _root_.solution : Continuous ((YB hI hP P.q).ptN2 P.q β) := by
  unfold GT.ptN2
  exact (hβ.1.continuous.norm.pow 2).mul
    (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2)))
end ReciprocityTheory.ChartRestriction.G.I2.Col
