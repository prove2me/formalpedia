-- Prove2me | solution 1 for GlobalTheory.AnPairing.ptB_trPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T09:50:43.867566+00:00
-- url     : https://prove2.me/submissions/b817e20f-1fd1-4287-9a04-c9b2dcb6fa35

import Mathlib
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_82.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ExistsChartComplexPoint
import Definitions.hex_de.hex_88.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueFamOfReps
import Definitions.hex_4f.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FormalThetaSumShiftPeriodDiv
import Definitions.hex_4a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SectionsEquivAnArcTheta
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_90.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPhiEqShift
import Theorems.hex_ee.hex_ab.Thm_GlobalTheory_AnPairing_ptB_fst
import Theorems.hex_d9.hex_e2.Thm_GlobalTheory_AnPairing_ptB_prB
import Theorems.hex_8a.hex_e3.Thm_GlobalTheory_AnPairing_base_b
import Theorems.hex_fe.hex_f9.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tr_fst
import Theorems.hex_09.hex_c0.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tr_pr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AnPairing
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open FrameValue TwistedTheta
variable {O : Type} [CommRing O] [StarRing O] [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ]
  {D : DegPre ℂ} [Module O D.X] {oa : D.OAct O} (d : GtDict D oa)
namespace GlobalTheory.AnPairing
theorem _root_.solution (z : Fin d.A.gB → ℂ) (v : d.A.V) : ptB d z ≫ DegPre.trPt D ℂ (d.ex₀ v).b = ptB d (z + v.2) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, tr_fst, ptB_fst, ptB_fst]
  · refine ((Category.assoc _ _ _).trans (congrArg (ptB d z ≫ ·) (tr_pr D ℂ _))).trans (Eq.trans ?_ (ptB_prB d _).symm)
    rw [MonObj.comp_mul, ptB_prB, ← Category.assoc, ptB_fst, base_b, d.u.ex_add]
end GlobalTheory.AnPairing
