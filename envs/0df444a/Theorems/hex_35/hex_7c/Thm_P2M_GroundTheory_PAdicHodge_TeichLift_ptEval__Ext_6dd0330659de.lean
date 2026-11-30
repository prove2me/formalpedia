-- Prove2me | Theorems.hex_35.hex_7c.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_ptEval__Ext_6dd0330659de
-- name    : P2M_GroundTheory_PAdicHodge_TeichLift_ptEval__Ext_6dd0330659de
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:09:27.681565+00:00
-- url     : https://prove2.me/theorems/357ca957-1310-5f26-85fa-d4cb17ce3e1f
-- title:
--   P2 M Ground Theory PAdic Hodge Teich Lift pt Eval  Ext 6dd0330659de: P2 M Ground Theory PAdic Hodge Teich Lift pt Eval  Ext 6dd0330659de
-- statement:
--   The P2 M Ground Theory PAdic Hodge Teich Lift pt Eval  Ext 6dd0330659de construction uses the P2 M Ground Theory PAdic Hodge Teich Lift pt Eval  Ext 6dd0330659de property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaPointDiv.lean#L184-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaPointDiv.lean#L184-L186

import Mathlib
import Definitions.hex_68.hex_b4.Def_GroundTheory_PAdicHodge_ExtRobbaPointEval
import Definitions.hex_0f.hex_ff.Def_GroundTheory_PAdicHodge_ExtRobbaPointDiv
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
  {ξ : T.int} (hξ : T.IsPrimOne ξ)
variable {ρ0 : Set.Ioo (0 : ℝ) 1}
variable (hr : T.ptRad ξ ≤ ρ0)

theorem P2M_GroundTheory_PAdicHodge_TeichLift_ptEval__Ext_6dd0330659de : T.ptEval hξ hr (T.ξExt ξ ρ0) = 0 := by sorry

alias «GroundTheory».«PAdicHodge».«TeichLift».«ptEval_ξExt» := P2M_GroundTheory_PAdicHodge_TeichLift_ptEval__Ext_6dd0330659de
