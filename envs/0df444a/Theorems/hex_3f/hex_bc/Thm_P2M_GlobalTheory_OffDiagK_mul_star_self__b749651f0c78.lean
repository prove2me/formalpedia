-- Prove2me | Theorems.hex_3f.hex_bc.Thm_P2M_GlobalTheory_OffDiagK_mul_star_self__b749651f0c78
-- name    : P2M_GlobalTheory_OffDiagK_mul_star_self__b749651f0c78
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:29:04.686263+00:00
-- url     : https://prove2.me/theorems/3fbc6a35-ce7d-56f0-a90e-d56f7f5a3e02
-- title:
--   P2 M Global Theory Off Diag K mul star self  b749651f0c78: P2 M Global Theory Off Diag K mul star self  b749651f0c78
-- statement:
--   The P2 M Global Theory Off Diag K mul star self  b749651f0c78 construction uses the P2 M Global Theory Off Diag K mul star self  b749651f0c78 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PseudoUnitaryOffDiagNormSqZeroIffMemMaxCompact.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PseudoUnitaryOffDiagNormSqZeroIffMemMaxCompact.lean#L19-L20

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

theorem P2M_GlobalTheory_OffDiagK_mul_star_self__b749651f0c78 (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by sorry

alias «GlobalTheory».«OffDiagK».«mul_star_self'» := P2M_GlobalTheory_OffDiagK_mul_star_self__b749651f0c78
