-- Prove2me | Theorems.hex_11.hex_99.Thm_GlobalTheory_Proof_ListFormLabels_clause_iff
-- name    : GlobalTheory.Proof.ListFormLabels.clause_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:19:27.07016+00:00
-- url     : https://prove2.me/theorems/119925e0-7d4b-51b6-80f7-77e9447160ba
-- title:
--   List Form Labels: clause iff
-- statement:
--   The List Form Labels construction uses the clause iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ListFormLabels.lean#L61-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ListFormLabels.lean#L61-L67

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

theorem GlobalTheory.Proof.ListFormLabels.clause_iff (D : D7) (σ : D.what₂.FT) (k : Fin 2) (v : D.nd.PlG k) :
    ListFormAt D σ k v ↔
      (BlockRootsAt D σ k v ∧
        (D.ntypes.cuspidal σ → ∀ lam : D.what₂.places.Pl, D.what₂.places.resChar lam ≠ D.host.g k →
          TameAt D σ k v lam)) := by sorry
