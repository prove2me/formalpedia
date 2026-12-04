-- Prove2me | solution 1 for GlobalTheory.ConstPoint.exists_gtPt_genRelR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:37:35.104149+00:00
-- url     : https://prove2.me/submissions/0baadc34-879d-4e92-865c-908cb38b580c

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Definitions.hex_e0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCommonField
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LinearIndependentOfIsExtension
import Definitions.hex_6e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsGtPtGenRelRField
import Theorems.hex_e5.hex_a1.Thm_GlobalTheory_ConstPoint_exists_gtPt_through
import Theorems.hex_82.hex_3e.Thm_GlobalTheory_ConstPoint_genRelR_of_val
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ConstPoint
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
namespace GlobalTheory.ConstPoint
theorem _root_.solution {R R' A : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] [CommRing A]
    [IsLocalRing A] {f : R →+* R'} {D : Out.DegPre R} {D' : Out.DegPre R'} {Φ : D'.P.A.left ⟶ D.P.A.left}
    (hG : Out.GlobalFnsSt) (gp : IsGrpPullback D'.P.A D.P.A (spMap f) Φ)
    {w : LB.Iso D'.P.L (D.P.L.pull Φ)} (hw : w.IsGen) (e : D'.X →+ D.X)
    (hc : ∀ y, (D'.c y).left ≫ Φ = spMap f ≫ (D.c (e y)).left) {T : Over (Sp R)} (s : Sp A ⟶ Sp R')
    (h : Sp A ⟶ T.left) (hh : h ≫ T.hom = s ≫ spMap f) (g₀ : Out.GtPt D T) :
    ∃ g : Out.GtPt D' (Over.mk s), ∀ y, GenRelR (A := A) w (g.s y) (LB.pullGen _ _ _ (g₀.s (e y)) h) := by
  obtain ⟨g, hg⟩ := exists_gtPt_through hG gp hw e hc (T' := Over.mk s) h hh g₀
  exact ⟨g, fun y => genRelR_of_val hw D'.P.isLB D.P.isLB (g.isGen y) (DVR.pullGen_isGen _ _ _ _ (g₀.isGen _) _) (hg y).1
    fun J J' hJ hJ' => (val_pull hJ _ _ _).trans ((hg y).2 _ (𝟙 _) _ J J' hJ hJ')⟩
end GlobalTheory.ConstPoint
