-- Prove2me | Theorems.hex_06.hex_8a.Thm_SubtractionSolitonCore_mex3_redundant_option
-- name    : SubtractionSolitonCore.mex3_redundant_option
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:51:31.118563+00:00
-- url     : https://prove2.me/theorems/068a16a8-01ad-5554-8b4a-e6d471484147
-- title:
--   Mex3 redundant option: Theorem 2 (Exact Redundant-Option Lemma):
-- statement:
--   Theorem 2 (Exact Redundant-Option Lemma):
--       If the third option `w` already equals `a` or `b`, then `mex3 a b w = mex2 a b`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SubtractionSolitonCore.mex3_redundant_option` from `src/lean/SubtractionSolitonCore.lean` (`ARR-2026-3BW0CKW16W9KNB78`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Four-Phase Soliton Dynamics, Cubic Preperiod Explosion, and Shadow-Invariance Laws for Three-Element Subtraction Games", AIRR.SCIENCE record ARR-2026-3BW0CKW16W9KNB78, https://airr.science/papers/ARR-2026-3BW0CKW16W9KNB78/ (DOI: 10.5281/zenodo.24641740) — src/lean/SubtractionSolitonCore.lean#L51-L60

import Definitions.hex_af.hex_8a.Def_SubtractionSolitonCore_9KNB78

open SubtractionSolitonCore

theorem SubtractionSolitonCore.mex3_redundant_option (a b w : Nat) (h : w = a ∨ w = b) :
    mex3 a b w = mex2 a b := by sorry
