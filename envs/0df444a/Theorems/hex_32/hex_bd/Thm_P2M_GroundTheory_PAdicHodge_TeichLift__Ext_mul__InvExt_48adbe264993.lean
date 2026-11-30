-- Prove2me | Theorems.hex_32.hex_bd.Thm_P2M_GroundTheory_PAdicHodge_TeichLift__Ext_mul__InvExt_48adbe264993
-- name    : P2M_GroundTheory_PAdicHodge_TeichLift__Ext_mul__InvExt_48adbe264993
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:35:46.270593+00:00
-- url     : https://prove2.me/theorems/32bd89f2-72ac-5489-bc06-13b2f62b54cc
-- title:
--   P2 M Ground Theory PAdic Hodge Teich Lift  Ext mul  Inv Ext 48adbe264993: P2 M Ground Theory PAdic Hodge Teich Lift  Ext mul  Inv Ext 48adbe264993
-- statement:
--   The P2 M Ground Theory PAdic Hodge Teich Lift  Ext mul  Inv Ext 48adbe264993 construction uses the P2 M Ground Theory PAdic Hodge Teich Lift  Ext mul  Inv Ext 48adbe264993 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaUnits.lean#L441-L444
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaUnits.lean#L441-L444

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

theorem P2M_GroundTheory_PAdicHodge_TeichLift__Ext_mul__InvExt_48adbe264993 (ρ1 : Set.Ioo (0 : ℝ) 1) : T.πExt ρ1 * T.πInvExt ρ1 = 1 := by sorry

alias «GroundTheory».«PAdicHodge».«TeichLift».«πExt_mul_πInvExt» := P2M_GroundTheory_PAdicHodge_TeichLift__Ext_mul__InvExt_48adbe264993
