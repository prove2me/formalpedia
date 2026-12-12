-- Prove2me | Theorems.hex_0b.hex_5b.Thm_UnconditionalPebbling_lemma_4_1_oneTwo_path_extraction
-- name    : UnconditionalPebbling.lemma_4_1_oneTwo_path_extraction
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:56:44.669906+00:00
-- url     : https://prove2.me/theorems/0b5b17ef-ca57-5aa5-8d83-f949a0d5058b
-- title:
--   Lemma 4 1 one Two path extraction: From any `IsOneTwoState n c cur` with `t = total n c ≥ 2`, reaching `IsStacked n cf`
-- statement:
--   From any `IsOneTwoState n c cur` with `t = total n c ≥ 2`, reaching `IsStacked n cf`
--       produces an exact simple path in `G` starting at `cur` that visits ALL `t - 1` occupied
--       vertices of `c`! Setting `c = (2 at v0, 1 elsewhere)` (`t = n + 1`) yields a Hamiltonian
--       path of `G` starting at `v0`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `UnconditionalPebbling.lemma_4_1_oneTwo_path_extraction` from `src/lean/UnconditionalPebblingCore.lean` (`ARR-2026-59118F8JZ78EJRFV`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Linear-Edge Perfectly Pebblable Graphs, Razor-Sharp Cone Boundaries, and Infinite Level-Wise Refutation of the Almost Stacked Hypothesis on Paths", AIRR.SCIENCE record ARR-2026-59118F8JZ78EJRFV, https://airr.science/papers/ARR-2026-59118F8JZ78EJRFV/ (DOI: 10.5281/zenodo.24731571) — src/lean/UnconditionalPebblingCore.lean#L1170-L1277

import Definitions.hex_c1.hex_db.Def_UnconditionalPebblingCore_8EJRFV

open UnconditionalPebbling

theorem UnconditionalPebbling.lemma_4_1_oneTwo_path_extraction {n : Nat} {G : SimpleGraph n} :
    ∀ {c cf : Config} {cur : Nat},
      PebReach G c cf → IsOneTwoState n c cur → IsStacked n cf →
      ∃ p : List Nat,
        p.length = total n c - 2 ∧
        cur ∉ p ∧ AllDistinct p ∧ IsValidPath G cur p ∧
        (∀ x, x ∈ p → x < n ∧ c x = 1) ∧
        (∀ x, x < n → x ≠ cur → c x = 1 → x ∈ p) := by sorry
