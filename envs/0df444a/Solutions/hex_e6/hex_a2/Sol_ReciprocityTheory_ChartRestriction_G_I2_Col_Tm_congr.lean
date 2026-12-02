-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.Col.Tm_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T11:27:14.364572+00:00
-- url     : https://prove2.me/submissions/ebe4875f-dced-4b34-b050-4b0d9f4e5f29

import Definitions.hex_8a.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_QuotientTorusMinimumBound
import Definitions.hex_71.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TranslationZeroModeLift
import Theorems.hex_7d.hex_93.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_Uh_add
import Theorems.hex_e9.hex_96.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_translation_zeroModeLift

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
  (hP : Ext.PackingCount) (q : ℕ) {β : EuclideanSpace ℂ (Fin (gB (IR I))) → ℂ}
  (hβ : β ∈ (YB hI hP q).Sec q)
include hI hβ
namespace ReciprocityTheory.ChartRestriction.G.I2.Col
theorem _root_.solution {γ γ' : X.L} (h : γ - γ' ∈ NIp X I) : Tm X I q β γ = Tm X I q β γ' := by
  have hd : ((γ - γ' : X.L) : Vsp X.dim) ∈ Ip X I := h
  unfold Tm
  have e : (γ : Vsp X.dim) = (γ' : Vsp X.dim) + ((γ - γ' : X.L) : Vsp X.dim) := by
    simp
  rw [e, ← Uh_add X q γ'.2 (γ - γ').2, translation_zeroModeLift hI hP q hβ hd]
end ReciprocityTheory.ChartRestriction.G.I2.Col
