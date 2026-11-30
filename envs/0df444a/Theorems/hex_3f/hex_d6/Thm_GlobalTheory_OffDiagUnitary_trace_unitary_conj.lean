-- Prove2me | Theorems.hex_3f.hex_d6.Thm_GlobalTheory_OffDiagUnitary_trace_unitary_conj
-- name    : GlobalTheory.OffDiagUnitary.trace_unitary_conj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:52:11.211793+00:00
-- url     : https://prove2.me/theorems/3fd6c1d5-eff8-472d-a616-fd56afbc0088
-- title:
--   Off Diag Unitary: trace unitary conj
-- statement:
--   The Off Diag Unitary construction uses the trace unitary conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OffDiagonalBlockSumSqNormBlockUnitaryInvariant.lean#L42-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OffDiagonalBlockSumSqNormBlockUnitaryInvariant.lean#L42-L50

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

theorem GlobalTheory.OffDiagUnitary.trace_unitary_conj {n : ℕ} (a b h : Matrix (Fin n) (Fin n) ℂ) (ha : aᴴ * a = 1)
    (hb : bᴴ * b = 1) : trace ((a * h * b)ᴴ * (a * h * b)) = trace (hᴴ * h) := by sorry
