-- Prove2me | Theorems.hex_3c.hex_ba.Thm_GlobalTheory_OffDiagUnitary_Qm_eq
-- name    : GlobalTheory.OffDiagUnitary.Qm_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:53:30.690855+00:00
-- url     : https://prove2.me/theorems/3cba08c2-f3fd-5e69-9108-e271e9f64951
-- title:
--   Off Diag Unitary: Qm eq
-- statement:
--   The Off Diag Unitary construction uses the Qm eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OffDiagonalBlockSumSqNormBlockUnitaryInvariant.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OffDiagonalBlockSumSqNormBlockUnitaryInvariant.lean#L19-L23

import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_07.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OffDiagonalBlockSumSqNormBlockUnitaryInvariant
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
open GlobalTheory GlobalTheory.OffDiagUnitary

theorem GlobalTheory.OffDiagUnitary.Qm_eq {n : ℕ} (ε : Fin n → Bool) : Qm ε = 1 - Pm ε := by sorry
