-- Prove2me | solution 1 for PositivityTheory.HtPt.Cd.comb_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:25:03.257687+00:00
-- url     : https://prove2.me/submissions/bdd6f3b0-9df8-4537-ab81-8946ecbe7e59

import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ToFirst
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_68.hex_75.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DifBijectiveOfParam
import Definitions.hex_09.hex_f4.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBIdJet
import Definitions.hex_10.hex_74.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CdUniv
import Theorems.hex_7a.hex_53.Thm_PositivityTheory_HtPt_Cd_tg_eq
import Theorems.hex_60.hex_2d.Thm_GlobalTheory_ChartCompare_comb_iff_sum
import Theorems.hex_cb.hex_4c.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsIso_refl
import Theorems.hex_c6.hex_7d.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_refl
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply



set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Cd
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.ChartCompare GlobalTheory.FrameTangent GlobalTheory.IndefiniteRowSideFullHecke.JetChartLaws
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)] {X0 : Scheme.{0}}
  {t : SAB H X0} {S : Type} [CommRing S] {x : Sp S ⟶ X0} {d : ℕ} (g : GermAt t x d)
namespace PositivityTheory.HtPt.Cd
theorem _root_.solution (a : Fin d → S) (w : Sp (DualNumber S) ⟶ t.G.left) :
    IsCombAtG t x g.tg a w ↔ (tv (gd g a)).left = w := by
  have e : g.tg = fun i => (tv (gd g (Pi.single ((Equiv.refl (Fin d)) i) 1))).left := funext (tg_eq g)
  have e₂ : ∑ i, a i • gd g (Pi.single i 1) = gd g a := by
    simp only [← map_smul, ← map_sum]
    congr 1
    funext k; simp [Pi.single_apply]
  rw [e, ← e₂]
  exact comb_iff_sum t x (Equiv.refl _) (fun i => gd g (Pi.single i 1)) a w
end PositivityTheory.HtPt.Cd
