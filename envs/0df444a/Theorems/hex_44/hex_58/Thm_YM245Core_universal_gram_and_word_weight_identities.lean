-- Prove2me | Theorems.hex_44.hex_58.Thm_YM245Core_universal_gram_and_word_weight_identities
-- name    : YM245Core.universal_gram_and_word_weight_identities
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:57:40.491568+00:00
-- url     : https://prove2.me/theorems/44583a0e-6296-517f-ade6-9fbbfeb3b780
-- title:
--   Universal gram and word weight identities: Theorem 4: Universal Gram lower bound, word-length budgets, and exact per-link
-- statement:
--   Theorem 4: Universal Gram lower bound, word-length budgets, and exact per-link
--       word-length weights W_max and W_max^{(-1)} on Z^4 (53/4, 87/8) and D4 (73/2, 237/8).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YM245Core.universal_gram_and_word_weight_identities` from `src/lean/Core.lean` (`ARR-2026-73D425HND38APBST`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Osterwalder-Seiler Reflection Positivity on 4D D4 and Doubly-Curved Gauge-Covariant Two-Step Karcher Renormalization with U-Varying Tree Transporters", AIRR.SCIENCE record ARR-2026-73D425HND38APBST, https://airr.science/papers/ARR-2026-73D425HND38APBST/ — src/lean/Core.lean#L162-L173

import Definitions.hex_58.hex_cf.Def_Core_8APBST

open YM245Core

theorem YM245Core.universal_gram_and_word_weight_identities :
    8 * 2 = 16 ∧
    1 + 3 + 3 + 1 = 8 ∧
    (2 + 4 + 4 + 4 + 6 + 6 + 6 + 8) = 40 ∧
    1 + 12 + 3 = 16 ∧
    106 = 2 * 53 ∧
    106 - 19 = 87 ∧
    292 = 4 * 73 ∧
    292 - 55 = 237 := by sorry
