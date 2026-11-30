-- Prove2me | solution 1 for P2M_GlobalTheory_AnPairing_isLift_fam__37d61b3e6f9d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T07:15:08.891685+00:00
-- url     : https://prove2.me/submissions/847b0157-7bd6-4f1b-b736-279d8a845c17

import Mathlib
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_82.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ExistsChartComplexPoint
import Definitions.hex_de.hex_88.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueFamOfReps
import Definitions.hex_4f.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FormalThetaSumShiftPeriodDiv
import Definitions.hex_4a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SectionsEquivAnArcTheta
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_90.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPhiEqShift
import Theorems.hex_d9.hex_e2.Thm_GlobalTheory_AnPairing_ptB_prB
import Theorems.hex_23.hex_51.Thm_GlobalTheory_AnPairing_comp_toUnit_comp
import Theorems.hex_00.hex_6e.Thm_GlobalTheory_CubeValues_ex_zero
import Theorems.hex_f5.hex_2a.Thm_GlobalTheory_GtDict_ex_zero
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
theorem _root_.solution (α : d.A.X) (z : Fin d.A.gB → ℂ) :
    IsLift d.u (DegPre.famφ D ℂ (d.eX α)) (ptB d z).left ![z, z + d.A.ct α, d.A.ct α, 0] := fun k => by
  have e : ∀ (q : DegPre.BF D ℂ ⟶ D.P.A) w, ptB d z ≫ q = d.u.ex w → (ptB d z).left ≫ q.left = (d.u.ex w).left :=
    fun q w hq => congrArg (fun m => m.left) hq
  fin_cases k
  · exact e _ z (ptB_prB d z)
  · exact e _ (z + d.A.ct α) ((MonObj.comp_mul _ _ _).trans (by rw [ptB_prB, comp_toUnit_comp, d.u.ex_add, d.ex_ct]))
  · exact e _ (d.A.ct α) (by rw [comp_toUnit_comp, d.ex_ct])
  · exact e _ 0 (by rw [comp_toUnit_comp, d.ex_zero])
end GlobalTheory.AnPairing
