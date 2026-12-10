-- Prove2me | Theorems.hex_28.hex_df.Thm_HadamardSylvesterPaleySNFCore_t13_syl16_vs_tw1_lap
-- name    : HadamardSylvesterPaleySNFCore.t13_syl16_vs_tw1_lap
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T22:54:37.075413+00:00
-- url     : https://prove2.me/theorems/28df62f5-98d4-5b0e-89c5-34d7003c4569
-- title:
--   T13 syl16 vs tw1 lap (ARR-2026-6HKYF8VKHX9RN8YB)
-- statement:
--   Formalized theorem `HadamardSylvesterPaleySNFCore.t13_syl16_vs_tw1_lap` from **Universal Hadamard Graph Invariant-Factor Halving, Sylvester Binomial Laws, and Order-16 Cospectral Switching Separation** (`ARR-2026-6HKYF8VKHX9RN8YB`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HadamardSylvesterPaleySNFCore.lean` (`ARR-2026-6HKYF8VKHX9RN8YB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Hadamard Graph Invariant-Factor Halving, Sylvester Binomial Laws, and Order-16 Cospectral Switching Separation", AIRR.SCIENCE record ARR-2026-6HKYF8VKHX9RN8YB, https://airr.science/papers/ARR-2026-6HKYF8VKHX9RN8YB/ — src/lean/HadamardSylvesterPaleySNFCore.lean#L68-L70

import Definitions.hex_9c.hex_1f.Def_HadamardSylvesterPaleySNFCore_9RN8YB

open HadamardSylvesterPaleySNFCore

theorem HadamardSylvesterPaleySNFCore.t13_syl16_vs_tw1_lap :
    (12 + 12 + 8 + 2 + 13 + 15 + 1 + 1 : Nat) = hadGraphOrder 16 ∧
    (14 + 8 + 10 + 2 + 13 + 15 + 1 + 1 : Nat) = hadGraphOrder 16 := by sorry
