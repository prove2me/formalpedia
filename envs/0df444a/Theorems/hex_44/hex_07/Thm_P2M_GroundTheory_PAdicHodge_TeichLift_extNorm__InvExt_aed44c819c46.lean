-- Prove2me | Theorems.hex_44.hex_07.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_extNorm__InvExt_aed44c819c46
-- name    : P2M_GroundTheory_PAdicHodge_TeichLift_extNorm__InvExt_aed44c819c46
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:35:05.592516+00:00
-- url     : https://prove2.me/theorems/44071b29-28b6-58f6-87ca-a6f8b71c77da
-- title:
--   P2 M Ground Theory PAdic Hodge Teich Lift ext Norm  Inv Ext aed44c819c46: P2 M Ground Theory PAdic Hodge Teich Lift ext Norm  Inv Ext aed44c819c46
-- statement:
--   The P2 M Ground Theory PAdic Hodge Teich Lift ext Norm  Inv Ext aed44c819c46 construction uses the P2 M Ground Theory PAdic Hodge Teich Lift ext Norm  Inv Ext aed44c819c46 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaUnits.lean#L452-L457
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaUnits.lean#L452-L457

import Mathlib
import Definitions.hex_ee.hex_3d.Def_GroundTheory_PAdicHodge_ExtRobbaUnion
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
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

theorem P2M_GroundTheory_PAdicHodge_TeichLift_extNorm__InvExt_aed44c819c46 (ρ : Set.Ioc (0 : ℝ) ρ1) :
    T.extNorm ρ1 ρ (T.πInvExt ρ1) = (ρ : ℝ)⁻¹ := by sorry

alias «GroundTheory».«PAdicHodge».«TeichLift».«extNorm_πInvExt» := P2M_GroundTheory_PAdicHodge_TeichLift_extNorm__InvExt_aed44c819c46
