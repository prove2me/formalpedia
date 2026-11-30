-- Prove2me | Theorems.hex_00.hex_71.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_ofRad__InvExt_8243754a4bf9
-- name    : P2M_GroundTheory_PAdicHodge_TeichLift_ofRad__InvExt_8243754a4bf9
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:40:39.003979+00:00
-- url     : https://prove2.me/theorems/00710a2b-5765-48a9-884e-a624e1bc354f
-- title:
--   P2 M Ground Theory PAdic Hodge Teich Lift of Rad  Inv Ext 8243754a4bf9: P2 M Ground Theory PAdic Hodge Teich Lift of Rad  Inv Ext 8243754a4bf9
-- statement:
--   The P2 M Ground Theory PAdic Hodge Teich Lift of Rad  Inv Ext 8243754a4bf9 construction uses the P2 M Ground Theory PAdic Hodge Teich Lift of Rad  Inv Ext 8243754a4bf9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaUnits.lean#L465-L468
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaUnits.lean#L465-L468

import Mathlib
import Definitions.hex_ee.hex_3d.Def_GroundTheory_PAdicHodge_ExtRobbaUnion
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
import Theorems.hex_41.hex_52.Thm_GroundTheory_PAdicHodge_TeichLift_Econ_le_Edag
import Theorems.hex_32.hex_86.Thm_GroundTheory_PAdicHodge_TeichLift_invSelf_mem_Econ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable {ρ1 : Set.Ioo (0 : ℝ) 1}
variable [CompleteSpace L]

theorem P2M_GroundTheory_PAdicHodge_TeichLift_ofRad__InvExt_8243754a4bf9 (ρ1 : Set.Ioo (0 : ℝ) 1) :
    T.ofRad ρ1 (T.πInvExt ρ1) =
      T.edagToTilde ⟨_, T.Econ_le_Edag ρ1 (T.invSelf_mem_Econ ρ1)⟩ := by sorry

alias «GroundTheory».«PAdicHodge».«TeichLift».«ofRad_πInvExt» := P2M_GroundTheory_PAdicHodge_TeichLift_ofRad__InvExt_8243754a4bf9
