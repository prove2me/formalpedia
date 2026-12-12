-- Prove2me | Theorems.hex_44.hex_f1.Thm_SubtractionSolitonCore_shadow_period_congruences
-- name    : SubtractionSolitonCore.shadow_period_congruences
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:51:19.306178+00:00
-- url     : https://prove2.me/theorems/44f19341-8054-5ad3-965b-6fea249c98ea
-- title:
--   Shadow period congruences: Theorem 12 (Exact Phase II & Phase IV Modular Shadow Congruences):
-- statement:
--   Theorem 12 (Exact Phase II & Phase IV Modular Shadow Congruences):
--       In Phase IV (`p = c + 1`), `p - c = 1`; in Phase II (`p = b + c`), `p - c = b`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SubtractionSolitonCore.shadow_period_congruences` from `src/lean/SubtractionSolitonCore.lean` (`ARR-2026-3BW0CKW16W9KNB78`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Four-Phase Soliton Dynamics, Cubic Preperiod Explosion, and Shadow-Invariance Laws for Three-Element Subtraction Games", AIRR.SCIENCE record ARR-2026-3BW0CKW16W9KNB78, https://airr.science/papers/ARR-2026-3BW0CKW16W9KNB78/ (DOI: 10.5281/zenodo.24641740) — src/lean/SubtractionSolitonCore.lean#L537-L541

import Definitions.hex_af.hex_8a.Def_SubtractionSolitonCore_9KNB78

open SubtractionSolitonCore

theorem SubtractionSolitonCore.shadow_period_congruences (b c : Nat) :
    (c + 1) - c = 1 ∧ (b + c) - c = b := by sorry
