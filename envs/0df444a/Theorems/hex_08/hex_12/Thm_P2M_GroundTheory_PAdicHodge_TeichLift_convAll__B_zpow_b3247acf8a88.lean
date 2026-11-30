-- Prove2me | Theorems.hex_08.hex_12.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_convAll__B_zpow_b3247acf8a88
-- name    : P2M_GroundTheory_PAdicHodge_TeichLift_convAll__B_zpow_b3247acf8a88
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:07:50.708297+00:00
-- url     : https://prove2.me/theorems/08123370-df45-50a1-a7c2-dcaedeb178d0
-- title:
--   P2 M Ground Theory PAdic Hodge Teich Lift conv All  B zpow b3247acf8a88: P2 M Ground Theory PAdic Hodge Teich Lift conv All  B zpow b3247acf8a88
-- statement:
--   The P2 M Ground Theory PAdic Hodge Teich Lift conv All  B zpow b3247acf8a88 construction uses the P2 M Ground Theory PAdic Hodge Teich Lift conv All  B zpow b3247acf8a88 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaFixedTerm.lean#L71-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaFixedTerm.lean#L71-L85

import Mathlib
import Definitions.hex_f9.hex_18.Def_GroundTheory_PAdicHodge_DMTeichBasic
import Definitions.hex_4a.hex_c4.Def_GroundTheory_PAdicHodge_DMTeichPow
import Definitions.hex_41.hex_0a.Def_GroundTheory_PAdicHodge_ExtRobbaFixedTerm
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
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable {T}

theorem P2M_GroundTheory_PAdicHodge_TeichLift_convAll__B_zpow_b3247acf8a88 (i : ℤ) : T.ConvAll (T.πB ^ i) := by sorry

alias «GroundTheory».«PAdicHodge».«TeichLift».«convAll_πB_zpow» := P2M_GroundTheory_PAdicHodge_TeichLift_convAll__B_zpow_b3247acf8a88
