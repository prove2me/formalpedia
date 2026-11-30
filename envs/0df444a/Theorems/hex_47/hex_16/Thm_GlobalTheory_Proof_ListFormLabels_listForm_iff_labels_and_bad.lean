-- Prove2me | Theorems.hex_47.hex_16.Thm_GlobalTheory_Proof_ListFormLabels_listForm_iff_labels_and_bad
-- name    : GlobalTheory.Proof.ListFormLabels.listForm_iff_labels_and_bad
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:55:49.304026+00:00
-- url     : https://prove2.me/theorems/47166423-9fa7-54a0-b0fc-088b0b593c15
-- title:
--   List Form Labels: list Form iff labels and bad
-- statement:
--   The List Form Labels construction uses the list Form iff labels and bad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ListFormLabels.lean#L77-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ListFormLabels.lean#L77-L83

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_82.hex_60.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_BlockRootsCuspidal
import Definitions.hex_64.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ListFormLabels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.ListFormLabels
open Formalism.BasicNotions GlobalTheory.IndefiniteRowSideFullHecke.BlockRootsCuspidal

theorem GlobalTheory.Proof.ListFormLabels.listForm_iff_labels_and_bad (D : D7) :
    Formalism.MainNotions.ArithmeticCylinders.ArchimedeanSignatureMatching D ↔
      LabelsAndTameInertia D ∧ ∀ σ, ¬ D.nd.goodRow σ → ∀ k v, ListFormAt D σ k v := by sorry
