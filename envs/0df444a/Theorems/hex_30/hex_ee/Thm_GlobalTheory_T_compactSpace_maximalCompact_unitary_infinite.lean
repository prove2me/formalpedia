-- Prove2me | Theorems.hex_30.hex_ee.Thm_GlobalTheory_T_compactSpace_maximalCompact_unitary_infinite
-- name    : GlobalTheory.T.compactSpace_maximalCompact_unitary_infinite
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:20:36.506744+00:00
-- url     : https://prove2.me/theorems/30ee8017-a4b0-59ae-a735-419e51e4d3b0
-- title:
--   T: compact Space maximal Compact unitary infinite
-- statement:
--   The T construction uses the compact Space maximal Compact unitary infinite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CompactSpaceMaximalCompactUnitaryInfiniteStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CompactSpaceMaximalCompactUnitaryInfiniteStatement.lean#L7-L8

import Mathlib
import Definitions.hex_6b.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CompactSpaceMaximalCompactUnitaryInfinite
import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_ba.hex_01.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CompactSpaceMaximalCompactUnitaryInfiniteStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CuspRep
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.compactSpace_maximalCompact_unitary_infinite : ∀ (E : Type) [Field E] (a : ℕ), CompactSpace (Kinf E a) := by sorry
