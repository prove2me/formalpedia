-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.TeichFrob.tildeFrob_edagToTilde
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:38:40.696012+00:00
-- url     : https://prove2.me/submissions/b669e4c4-a4ef-4820-a11c-4413c07163d4

import Mathlib
import Definitions.hex_2e.hex_1b.Def_GroundTheory_PAdicHodge_ExtRobbaComplete
import Definitions.hex_5f.hex_9b.Def_GroundTheory_PAdicHodge_ExtRobbaFrob
import Definitions.hex_ee.hex_3d.Def_GroundTheory_PAdicHodge_ExtRobbaUnion
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_cb.hex_3f.Thm_GroundTheory_PAdicHodge_TeichLift_mem_Edag
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable {T} (F : T.TeichFrob)
namespace GroundTheory.PAdicHodge.TeichLift.TeichFrob
theorem _root_.solution (b : T.Edag) :
    F.tildeFrob (T.edagToTilde b) = T.edagToTilde (F.edagEquiv b) := by
  obtain ⟨σ, hσ⟩ := T.mem_Edag.1 b.2
  have hb : T.edagToTilde b = T.econToTilde σ ⟨b, hσ⟩ := T.edagFun_eq b hσ
  rw [hb]
  change _ = T.edagFun (F.edagEquiv b)
  rw [T.edagFun_eq (F.edagEquiv b) (F.toB_mem_Econ_iff.2 hσ)]
  simp only [econToTilde, RingHom.comp_apply]
  rw [tildeFrob_ofRad]
  congr 1
  exact F.extFrob_coe σ ⟨b, hσ⟩
end GroundTheory.PAdicHodge.TeichLift.TeichFrob
