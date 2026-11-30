-- Prove2me | solution 1 for GlobalTheory.TorusModel.mul_smulPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:40:00.699384+00:00
-- url     : https://prove2.me/submissions/7adcc6f4-e04f-4587-bd10-f420fa25a41f

import Mathlib
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
import Definitions.hex_8b.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GtActIffEqGtSmul
import Definitions.hex_0d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsSmulPtSmulPt
import Theorems.hex_4b.hex_bc.Thm_GlobalTheory_TorusModel_pt_ext
import Theorems.hex_75.hex_49.Thm_GlobalTheory_TorusModel_smulPt_b
import Theorems.hex_89.hex_10.Thm_GlobalTheory_TorusModel_smulPt_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorusModel
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.TorusExt GlobalTheory.FormalPoint
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {T T' : Over (Spec (CommRingCat.of R))}
variable {O : Type} [CommRing O] [StarRing O] [Module O D.X] (hG : GlobalFnsSt) (oa : D.OAct O)
namespace GlobalTheory.TorusModel
theorem _root_.solution (a a' : O) (g : GtPt D T) : smulPt hG oa (a * a') g = smulPt hG oa a (smulPt hG oa a' g) := by
  have := oa.onB.hom a'
  have := oa.onB.hom (star a)
  refine pt_ext (by rw [smulPt_b, smulPt_b, smulPt_b, oa.onB.map_mul, Category.assoc]) fun χ y J hJ => ?_
  rw [smulPt_val hG oa _ _ χ hJ, smulPt_val hG oa _ _ χ hJ, smulPt_val hG oa _ _ _ hJ,
    IsRos.val_comp hG D.P.isAb D.P.isLB (by rw [star_mul, oa.onB.map_mul]) (oa.onB.map_mul a a')
      (rosGen_isRos hG oa (a * a')) (rosGen_isRos hG oa a) (rosGen_isRos hG oa a') hJ,
    smulPt_b, cPoint_smul oa, star_mul, mul_smul, _root_.mul_assoc]
end GlobalTheory.TorusModel
