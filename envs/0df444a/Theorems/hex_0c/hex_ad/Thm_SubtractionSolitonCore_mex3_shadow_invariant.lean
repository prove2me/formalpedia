-- Prove2me | Theorems.hex_0c.hex_ad.Thm_SubtractionSolitonCore_mex3_shadow_invariant
-- name    : SubtractionSolitonCore.mex3_shadow_invariant
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:49:49.988754+00:00
-- url     : https://prove2.me/theorems/0cadd8d5-a329-5540-961c-53a331a60cd9
-- title:
--   Mex3 shadow invariant: Theorem 1 (Universal Shadow-Invariance Lemma):
-- statement:
--   Theorem 1 (Universal Shadow-Invariance Lemma):
--       If `v = mex2 a b` and a third option `w` satisfies `w ≠ v`, then adjoining `w`
--       never alters the minimum excluded value: `mex3 a b w = mex2 a b`.
--       This simultaneously proves both the `+1` Shadow Lemma (`-c ≡ +1 (mod c+1)`)
--       and the `+b` Shadow Lemma (`-c ≡ +b (mod b+c)`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SubtractionSolitonCore.mex3_shadow_invariant` from `src/lean/SubtractionSolitonCore.lean` (`ARR-2026-3BW0CKW16W9KNB78`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Four-Phase Soliton Dynamics, Cubic Preperiod Explosion, and Shadow-Invariance Laws for Three-Element Subtraction Games", AIRR.SCIENCE record ARR-2026-3BW0CKW16W9KNB78, https://airr.science/papers/ARR-2026-3BW0CKW16W9KNB78/ (DOI: 10.5281/zenodo.24641740) — src/lean/SubtractionSolitonCore.lean#L27-L49

import Definitions.hex_af.hex_8a.Def_SubtractionSolitonCore_9KNB78

open SubtractionSolitonCore

theorem SubtractionSolitonCore.mex3_shadow_invariant (a b w : Nat) (h : w ≠ mex2 a b) :
    mex3 a b w = mex2 a b := by sorry
