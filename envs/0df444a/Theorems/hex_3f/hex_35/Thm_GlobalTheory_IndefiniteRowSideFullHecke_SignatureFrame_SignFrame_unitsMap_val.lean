-- Prove2me | Theorems.hex_3f.hex_35.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SignatureFrame_SignFrame_unitsMap_val
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.SignatureFrame.SignFrame.unitsMap_val
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T03:52:30.239431+00:00
-- url     : https://prove2.me/theorems/3f35a59f-99f7-4b46-b64c-7c325c9c6e7f
-- title:
--   Sign Frame: units Map val
-- statement:
--   The Sign Frame construction uses the units Map val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/SignatureFrame.lean#L34-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/SignatureFrame.lean#L34-L36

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

theorem GlobalTheory.IndefiniteRowSideFullHecke.SignatureFrame.SignFrame.unitsMap_val (F : SignFrame ε P Q) (g : GL (Fin P ⊕ Fin Q) ℂ) :
    (F.unitsMap g : Matrix (Fin n) (Fin n) ℂ) =
      Matrix.reindex F.e F.e (g : Matrix (Fin P ⊕ Fin Q) (Fin P ⊕ Fin Q) ℂ) := by sorry
