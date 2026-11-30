-- Prove2me | Theorems.hex_42.hex_14.Thm_GlobalTheory_T_isCompact_pseudoUnitary_offDiag_norm_sublevel
-- name    : GlobalTheory.T.isCompact_pseudoUnitary_offDiag_norm_sublevel
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:28:01.755307+00:00
-- url     : https://prove2.me/theorems/42145b6c-7018-522d-8dfc-e07ea44a9552
-- title:
--   T: is Compact pseudo Unitary off Diag norm sublevel
-- statement:
--   The T construction uses the is Compact pseudo Unitary off Diag norm sublevel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCompactPseudoUnitaryOffDiagNormSublevelStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCompactPseudoUnitaryOffDiagNormSublevelStatement.lean#L7-L8

import Mathlib
import Definitions.hex_a5.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactPseudoUnitaryOffDiagNormSublevel
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_0f.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactPseudoUnitaryOffDiagNormSublevelStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open Formalism.REAL (UJ KG toM toMK muK expG inG Jm Kset)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isCompact_pseudoUnitary_offDiag_norm_sublevel : ∀ (n : ℕ) (ε : Fin n → Bool) (C : ℝ), IsCompact {g : UJ ε | ∑ z : {z : Fin n × Fin n // ε z.1 = true ∧ ε z.2 = false}, ‖(toM g) z.1.1 z.1.2‖ ^ 2 ≤ C} := by sorry
