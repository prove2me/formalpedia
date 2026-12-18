-- Prove2me | solution 1 for GlobalTheory.UChart.SepBModel.exists_not_sepB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T01:22:26.256596+00:00
-- url     : https://prove2.me/submissions/a28eb719-ad74-4bbd-bf96-ff5f841494fb

import Mathlib
import Definitions.hex_dc.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FromBaseAlt
import Definitions.hex_92.hex_93.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUnifOfIsMumfordOf
import Definitions.hex_fa.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorusMemOfSepAtBTate
import Theorems.hex_3b.hex_8a.Thm_GlobalTheory_UChart_SepBModel_not_sepB_point
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_a1.hex_55.Thm_GlobalTheory_UChart_exists_monoFam_nontrivial
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UChart GlobalTheory.UChart.SepBModel
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H}
namespace GlobalTheory.UChart.SepBModel
theorem _root_.solution : ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : IsCMField E) (H : Host E) (Dw : Datum H)
    (l : Geo.Tor.Level H) (Xo : Moduli Dw l) (c : Coeff l) (φ : InvFun (𝓞 E)),
    IsPolFan H.bar (min Dw.p Dw.q) φ ∧ NoSelfInt H.bar (min Dw.p Dw.q) φ ∧
      ¬ SepB Xo c φ (S := Sp c.F) (pullback.snd _ _) := by
  obtain ⟨E, _, _, _, H, Dw, l, Xo, c, φ, C, h₁, h₂, h₃, -, h₅⟩ := exists_monoFam_nontrivial
  exact ⟨E, _, _, _, H, Dw, l, Xo, c, φ, h₁, h₂, not_sepB_point C h₃ h₅⟩
end GlobalTheory.UChart.SepBModel
