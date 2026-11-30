-- Prove2me | Theorems.hex_3f.hex_a8.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SignatureFrame_SignFrame_measurable_toDiag
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.SignatureFrame.SignFrame.measurable_toDiag
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T03:53:57.588912+00:00
-- url     : https://prove2.me/theorems/3fa83703-a536-4ebb-a076-78f22e757284
-- title:
--   Sign Frame: measurable to Diag
-- statement:
--   The Sign Frame construction uses the measurable to Diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/SignatureFrame.lean#L63-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/SignatureFrame.lean#L63-L65

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_9c.hex_48.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SignatureFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.SignatureFrame
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants
variable {n P Q : ℕ} {ε : Fin n → Bool}

theorem GlobalTheory.IndefiniteRowSideFullHecke.SignatureFrame.SignFrame.measurable_toDiag (F : SignFrame ε P Q) : Measurable F.toDiag := by sorry
