-- Prove2me | Theorems.hex_01.hex_be.Thm_GlobalTheory_FockLowDeg_trace_Eab_diag
-- name    : GlobalTheory.FockLowDeg.trace_Eab_diag
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:03:46.207153+00:00
-- url     : https://prove2.me/theorems/01be4301-5896-5796-8e42-24511f976c19
-- title:
--   Fock Low Deg: trace Eab diag
-- statement:
--   The Fock Low Deg construction uses the trace Eab diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterComponentDegreeLowerBound.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterComponentDegreeLowerBound.lean#L19-L20

import Mathlib
import Definitions.hex_10.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemTensSpan
import Definitions.hex_dd.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterComponentDegreeLowerBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FockLowDeg
open MvPolynomial Formalism.BasicNotions.TH

theorem GlobalTheory.FockLowDeg.trace_Eab_diag {P Q : ℕ} (a : Ix P Q) : (Eab a a : Mat P Q).trace = 1 := by sorry
