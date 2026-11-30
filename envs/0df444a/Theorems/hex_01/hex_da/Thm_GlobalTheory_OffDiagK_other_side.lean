-- Prove2me | Theorems.hex_01.hex_da.Thm_GlobalTheory_OffDiagK_other_side
-- name    : GlobalTheory.OffDiagK.other_side
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:51:51.268867+00:00
-- url     : https://prove2.me/theorems/01da7722-5959-41f6-9855-b450d634a6cf
-- title:
--   Off Diag K: other side
-- statement:
--   The Off Diag K construction uses the other side property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PseudoUnitaryOffDiagNormSqZeroIffMemMaxCompact.lean#L46-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PseudoUnitaryOffDiagNormSqZeroIffMemMaxCompact.lean#L46-L54

import Mathlib
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_74.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PseudoUnitaryOffDiagNormSqZeroIffMemMaxCompact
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
open GlobalTheory GlobalTheory.OffDiagK

theorem GlobalTheory.OffDiagK.other_side {n : ℕ} (ε : Fin n → Bool) (M : Matrix (Fin n) (Fin n) ℂ)
    (h : Mᴴ * Jm ε * M = Jm ε) : M * Jm ε * Mᴴ = Jm ε := by sorry
