-- Prove2me | Theorems.hex_1d.hex_a9.Thm_GlobalTheory_T_isCompact_unitaryPointsAtPlace_fst_mem_compact
-- name    : GlobalTheory.T.isCompact_unitaryPointsAtPlace_fst_mem_compact
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:15:13.450877+00:00
-- url     : https://prove2.me/theorems/1da99473-e956-5431-845f-b890adb3b04f
-- title:
--   T: is Compact unitary Points At Place fst mem compact
-- statement:
--   The T construction uses the is Compact unitary Points At Place fst mem compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCompactUnitaryPointsAtPlaceFstMemCompactStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCompactUnitaryPointsAtPlaceFstMemCompactStatement.lean#L8-L9

import Mathlib
import Definitions.hex_bc.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactUnitaryPointsAtPlaceFstMemCompact
import Mathlib
import Definitions.hex_c6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMemIntV
import Definitions.hex_e5.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactUnitaryPointsAtPlaceFstMemCompactStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.OrbFinAf
open scoped TensorProduct Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isCompact_unitaryPointsAtPlace_fst_mem_compact : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (v : AwayP p), letI : TopologicalSpace (Qv v ⊗[ℚ] G.C) := moduleTopology (Qv v) (Qv v ⊗[ℚ] G.C); ∀ K : Set (Qv v ⊗[ℚ] G.C)ˣ, IsCompact K → IsCompact {d : Gv G v | (d : (Qv v ⊗[ℚ] G.C)ˣ × (Qv v)ˣ).1 ∈ K} := by sorry
