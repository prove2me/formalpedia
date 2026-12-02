-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.Col.PhiE_jj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T12:07:12.044159+00:00
-- url     : https://prove2.me/submissions/d06f72fa-f4bb-4df0-83ee-2901324d3341

import Definitions.hex_63.hex_71.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ThresholdGeDimension
import Definitions.hex_d4.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ContinuousPointNormSqQuotient
import Theorems.hex_e7.hex_37.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_uc_add
import Theorems.hex_a4.hex_61.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_wmap_jj
import Theorems.hex_b8.hex_3d.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_z_jj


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
theorem _root_.solution (v : Vsp X.dim) (t : EuclideanSpace ℂ (Fin (gB (IR I)))) :
    PhiE hI hP β (v + jj (IR I) t) = ∑' c : Qc X I, ENNReal.ofReal (wc X I P.q c v *
      (YB hI hP P.q).ptN2 P.q β (wmap (IR I) (v - ((Quotient.out c : X.L) : Vsp X.dim)) + t)) := by
  unfold PhiE
  congr 1; funext c
  have hu : uc (IR I) (v + jj (IR I) t) = uc (IR I) v := by
    rw [uc_add]; simp [uc, z_jj]
  have hw : wmap (IR I) (v + jj (IR I) t - ((Quotient.out c : X.L) : Vsp X.dim)) =
      wmap (IR I) (v - ((Quotient.out c : X.L) : Vsp X.dim)) + t := by
    rw [show v + jj (IR I) t - ((Quotient.out c : X.L) : Vsp X.dim) =
      (v - ((Quotient.out c : X.L) : Vsp X.dim)) + jj (IR I) t by abel, map_add, wmap_jj]
  simp only [wc, hu, hw]
end ReciprocityTheory.ChartRestriction.G.I2.Col
