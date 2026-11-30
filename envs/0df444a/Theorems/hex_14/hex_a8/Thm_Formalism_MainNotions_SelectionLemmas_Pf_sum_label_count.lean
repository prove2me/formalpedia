-- Prove2me | Theorems.hex_14.hex_a8.Thm_Formalism_MainNotions_SelectionLemmas_Pf_sum_label_count
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.sum_label_count
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:46:27.068198+00:00
-- url     : https://prove2.me/theorems/14a8dbc7-1af2-5e21-9051-cbc8f5e5f7c9
-- title:
--   Pf: sum label count
-- statement:
--   The Pf construction uses the sum label count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/FactorialMulChooseEqProdRange.lean#L58-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/FactorialMulChooseEqProdRange.lean#L58-L92

import Definitions.hex_56.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_RestCountOf
import Definitions.hex_ce.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_FactorialMulChooseEqProdRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Finset

theorem Formalism.MainNotions.SelectionLemmas.Pf.sum_label_count (k n P : ℕ) (hk : 0 < k) (hP : 0 < P) (hn : k * P ≤ n) (S : Finset (Fin k → ℕ))
    (hS : ∀ v : Fin k → ℕ, (∀ c, v c < P) → ∑ c, v c ≤ n → (∑ c, v c) % P = n % P → v ∈ S) :
    P ^ (k - 1) ≤ S.card := by sorry
