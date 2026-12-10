-- Prove2me | Theorems.hex_2c.hex_ac.Thm_HadamardSylvesterPaleySNFCore_t06_syl16_binom
-- name    : HadamardSylvesterPaleySNFCore.t06_syl16_binom
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T22:53:55.564926+00:00
-- url     : https://prove2.me/theorems/2cac2fbb-5224-5e4e-bea0-5f27f37ddced
-- title:
--   T06 syl16 binom (ARR-2026-6HKYF8VKHX9RN8YB)
-- statement:
--   Formalized theorem `HadamardSylvesterPaleySNFCore.t06_syl16_binom` from **Universal Hadamard Graph Invariant-Factor Halving, Sylvester Binomial Laws, and Order-16 Cospectral Switching Separation** (`ARR-2026-6HKYF8VKHX9RN8YB`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HadamardSylvesterPaleySNFCore.lean` (`ARR-2026-6HKYF8VKHX9RN8YB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Hadamard Graph Invariant-Factor Halving, Sylvester Binomial Laws, and Order-16 Cospectral Switching Separation", AIRR.SCIENCE record ARR-2026-6HKYF8VKHX9RN8YB, https://airr.science/papers/ARR-2026-6HKYF8VKHX9RN8YB/ — src/lean/HadamardSylvesterPaleySNFCore.lean#L46-L47

import Definitions.hex_9c.hex_1f.Def_HadamardSylvesterPaleySNFCore_9RN8YB

open HadamardSylvesterPaleySNFCore

theorem HadamardSylvesterPaleySNFCore.t06_syl16_binom :
    binom 4 0 + binom 4 1 + binom 4 2 + binom 4 3 + binom 4 4 = 16 := by sorry
