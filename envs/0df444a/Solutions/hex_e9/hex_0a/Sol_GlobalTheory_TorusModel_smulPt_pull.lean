-- Prove2me | solution 1 for GlobalTheory.TorusModel.smulPt_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:30:19.191958+00:00
-- url     : https://prove2.me/submissions/66916e5a-56b2-41b0-905d-1d05226e5723

import Mathlib
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
import Definitions.hex_8b.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GtActIffEqGtSmul
import Definitions.hex_0d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsSmulPtSmulPt
import Theorems.hex_2f.hex_e6.Thm_GlobalTheory_TorusModel_isPull_iff
import Theorems.hex_d0.hex_a4.Thm_GlobalTheory_TorusModel_isSmulPt_smulPt
import Theorems.hex_75.hex_49.Thm_GlobalTheory_TorusModel_smulPt_b
import Theorems.hex_89.hex_10.Thm_GlobalTheory_TorusModel_smulPt_val
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr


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
theorem _root_.solution (a : O) (k : T' ⟶ T) {g : GtPt D T} {g' : GtPt D T'} (h : GtPt.IsPull k.left g g') :
    GtPt.IsPull k.left (smulPt hG oa a g) (smulPt hG oa a g') := by
  obtain ⟨b, v⟩ := (isPull_iff _ _ _).1 h
  refine (isPull_iff _ _ _).2 ⟨by rw [smulPt_b, smulPt_b, b, Category.assoc], fun χ y J hJ => ?_⟩
  rw [smulPt_val hG oa a _ χ hJ, v _ y J hJ, b]
  exact (val_smul oa a g _ χ k hJ).symm.trans (val_corr hJ ((isSmulPt_smulPt hG oa a g).2 _
    (rosGen_isRos hG oa a).1 (rosGen_isRos hG oa a).2 χ) _)
end GlobalTheory.TorusModel
