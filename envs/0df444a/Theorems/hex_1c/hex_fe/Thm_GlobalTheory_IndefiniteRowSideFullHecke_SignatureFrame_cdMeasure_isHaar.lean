-- Prove2me | Theorems.hex_1c.hex_fe.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SignatureFrame_cdMeasure_isHaar
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.SignatureFrame.cdMeasure_isHaar
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T04:01:03.657613+00:00
-- url     : https://prove2.me/theorems/1cfe3dea-975f-5637-9aae-c6cbc226b456
-- title:
--   Signature Frame: cd Measure is Haar
-- statement:
--   The Signature Frame construction uses the cd Measure is Haar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/SignatureFrame.lean#L109-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/SignatureFrame.lean#L109-L113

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

theorem GlobalTheory.IndefiniteRowSideFullHecke.SignatureFrame.cdMeasure_isHaar (c : CDHaar) (F : SignFrame ε P Q) : (cdMeasure c F).IsHaarMeasure := by sorry
