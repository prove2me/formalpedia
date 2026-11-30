-- Prove2me | solution 1 for GlobalTheory.GermSectionCompare.val_eLG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:48:58.362732+00:00
-- url     : https://prove2.me/submissions/7a6ce3b9-984f-483e-8803-4ba3d45f42da

import Mathlib
import Definitions.hex_18.hex_ed.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_PrimitiveGermFrames
import Definitions.hex_46.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsChartIff
import Definitions.hex_79.hex_e1.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermDJet
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_c6.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBCorr
import Definitions.hex_9d.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsGermGIffExistsFrame
import Theorems.hex_71.hex_d7.Thm_GlobalTheory_GermSectionCompare_val_genCast
import Theorems.hex_d2.hex_53.Thm_GlobalTheory_GermSectionCompare_subst2_eq
import Theorems.hex_47.hex_7f.Thm_GlobalTheory_GermSectionCompare_val_primEquiv
import Theorems.hex_68.hex_8d.Thm_GlobalTheory_GermSectionCompare_frameEquiv_apply
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GermSectionCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.IndefiniteRowSideFullHecke.JetChartLaws GlobalTheory.IndefiniteRowSideFullHecke.RigidAdjointFrameLaws GlobalTheory.IndefiniteRowSideFullHecke.PrimitiveGermFrames Formalism.MainNotions.ModuliIntegralCharts.H1.GermD
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X₀ : Scheme.{0}} (t : SAB H X₀)
variable {S : Type} [CommRing S] (x : Sp S ⟶ X₀) {d : ℕ}
variable {t x}
variable {j : JetPts t.G x d} (act : 𝓞 E → Germ.Pt S 1 d) (e : FrameFam t.G x t.PP.L j) (w : PrimIso t)
namespace GlobalTheory.GermSectionCompare
theorem _root_.solution (m : ℕ) (y : (jOG x d m 1).left) {J : ((jOG x d m 1).left ⟶ t.G.left) → t.PP.L.ι}
    (hJ : Good t.PP.L y J) :
    val (eLG t x d (chartEquiv t x j) act (frameEquiv t x j e) (primEquiv t w) m) (𝟙 _) y J =
      (val (LB.pullGen t.PP.L _ _ (primGen t.G t.PP.L (t.act.act H.w0) w) (jPt t.G x j 1 m 0).left) (𝟙 _) y J)⁻¹ *
        val (frAt e (n := 1) m (Germ.pt S d 0) (Germ.comp1 (act H.w0) (Germ.pt S d 0))) (𝟙 _) y J := by
  refine (val_mul hJ _ _ _).trans (congrArg₂ (· * ·) ?_ ?_)
  · exact (val_pull hJ _ _ _).trans ((val_primEquiv t w _ y hJ).trans (congrArg (·⁻¹) (val_pull hJ _ _ _).symm))
  · refine (val_pull hJ _ _ _).trans (Eq.trans ?_ (val_pull hJ _ _ _).symm)
    rw [subst2_eq, frameEquiv_apply]
    exact val_genCast (L := t.PP.L) lamε (lamφ_eq t x j m) (e m) _ y J
end GlobalTheory.GermSectionCompare
