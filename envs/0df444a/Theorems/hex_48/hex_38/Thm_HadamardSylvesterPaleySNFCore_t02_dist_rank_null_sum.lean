-- Prove2me | Theorems.hex_48.hex_38.Thm_HadamardSylvesterPaleySNFCore_t02_dist_rank_null_sum
-- name    : HadamardSylvesterPaleySNFCore.t02_dist_rank_null_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T22:53:18.183415+00:00
-- url     : https://prove2.me/theorems/4838ff89-c95c-529b-9a17-76347bf2b1f4
-- title:
--   T02 dist rank null sum (ARR-2026-6HKYF8VKHX9RN8YB)
-- statement:
--   Formalized theorem `HadamardSylvesterPaleySNFCore.t02_dist_rank_null_sum` from **Universal Hadamard Graph Invariant-Factor Halving, Sylvester Binomial Laws, and Order-16 Cospectral Switching Separation** (`ARR-2026-6HKYF8VKHX9RN8YB`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HadamardSylvesterPaleySNFCore.lean` (`ARR-2026-6HKYF8VKHX9RN8YB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Hadamard Graph Invariant-Factor Halving, Sylvester Binomial Laws, and Order-16 Cospectral Switching Separation", AIRR.SCIENCE record ARR-2026-6HKYF8VKHX9RN8YB, https://airr.science/papers/ARR-2026-6HKYF8VKHX9RN8YB/ — src/lean/HadamardSylvesterPaleySNFCore.lean#L31-L34

import Definitions.hex_9c.hex_1f.Def_HadamardSylvesterPaleySNFCore_9RN8YB

open HadamardSylvesterPaleySNFCore

theorem HadamardSylvesterPaleySNFCore.t02_dist_rank_null_sum (n : Nat) (hn : 1 ≤ n) :
    hadDistRankGe8 n + hadDistNullGe8 n = hadGraphOrder n := by sorry
