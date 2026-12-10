-- Prove2me | Theorems.hex_2b.hex_ed.Thm_HadamardSylvesterPaleySNFCore_t12_syl16_vs_tw1_adj
-- name    : HadamardSylvesterPaleySNFCore.t12_syl16_vs_tw1_adj
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T22:54:31.394625+00:00
-- url     : https://prove2.me/theorems/2bed4b6d-99bd-5ba3-a6c3-2eedb0d8aae5
-- title:
--   T12 syl16 vs tw1 adj (ARR-2026-6HKYF8VKHX9RN8YB)
-- statement:
--   Formalized theorem `HadamardSylvesterPaleySNFCore.t12_syl16_vs_tw1_adj` from **Universal Hadamard Graph Invariant-Factor Halving, Sylvester Binomial Laws, and Order-16 Cospectral Switching Separation** (`ARR-2026-6HKYF8VKHX9RN8YB`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HadamardSylvesterPaleySNFCore.lean` (`ARR-2026-6HKYF8VKHX9RN8YB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Hadamard Graph Invariant-Factor Halving, Sylvester Binomial Laws, and Order-16 Cospectral Switching Separation", AIRR.SCIENCE record ARR-2026-6HKYF8VKHX9RN8YB, https://airr.science/papers/ARR-2026-6HKYF8VKHX9RN8YB/ — src/lean/HadamardSylvesterPaleySNFCore.lean#L64-L66

import Definitions.hex_9c.hex_1f.Def_HadamardSylvesterPaleySNFCore_9RN8YB

open HadamardSylvesterPaleySNFCore

theorem HadamardSylvesterPaleySNFCore.t12_syl16_vs_tw1_adj :
    (12 + 12 + 8 + 2 + 30 : Nat) = hadGraphOrder 16 ∧
    (14 + 8 + 10 + 2 + 30 : Nat) = hadGraphOrder 16 := by sorry
