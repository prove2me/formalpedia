-- Prove2me | Theorems.hex_0c.hex_86.Thm_GlobalTheory_CoordProdDeriv_card_filter_cons
-- name    : GlobalTheory.CoordProdDeriv.card_filter_cons
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:41:37.05987+00:00
-- url     : https://prove2.me/theorems/0c866ff4-ce7c-5c05-959e-cafe9b965c74
-- title:
--   Coord Prod Deriv: card filter cons
-- statement:
--   The Coord Prod Deriv construction uses the card filter cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IteratedFDerivProdCoordAt.lean#L7-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IteratedFDerivProdCoordAt.lean#L7-L12

import Mathlib
import Definitions.hex_99.hex_23.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IteratedFDerivProdCoordAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open GlobalTheory GlobalTheory.CoordProdDeriv

theorem GlobalTheory.CoordProdDeriv.card_filter_cons {g k : ℕ} (a : Fin g) (σ : Fin k → Fin g) (i : Fin g) :
    (Finset.univ.filter (fun j => (Fin.cons a σ : Fin (k + 1) → Fin g) j = i)).card
      = (Finset.univ.filter (fun j => σ j = i)).card + if a = i then 1 else 0 := by sorry
