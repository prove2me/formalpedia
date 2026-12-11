-- Prove2me | Theorems.hex_18.hex_fa.Thm_PathJoinMonoid_T15_example_5_2_alternating_chain
-- name    : PathJoinMonoid.T15_example_5_2_alternating_chain
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:27:30.818293+00:00
-- url     : https://prove2.me/theorems/18fad69f-f408-5849-ac25-097fc36b615d
-- title:
--   T15 example 5 2 alternating chain: T15: Exact Pinzon et al. Example 5.2 closed form: (-E_11)^k = diag((-1)^k, 0) for all k >= 1
-- statement:
--   T15: Exact Pinzon et al. Example 5.2 closed form: (-E_11)^k = diag((-1)^k, 0) for all k >= 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PathJoinMonoid.T15_example_5_2_alternating_chain` from `src/lean/PathJoinMonoidCert.lean` (`ARR-2026-37R6F4Q2RY8Z6TNR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Tree Collapse, Complete 13-Element Green's Eggbox Structure, and Exact Cycle-Escape Laws for 1-Joined Graph Adjacency Determinants", AIRR.SCIENCE record ARR-2026-37R6F4Q2RY8Z6TNR, https://airr.science/papers/ARR-2026-37R6F4Q2RY8Z6TNR/ (DOI: 10.5281/zenodo.24641996) — src/lean/PathJoinMonoidCert.lean#L210-L222

import Definitions.hex_96.hex_d3.Def_PathJoinMonoidCert_8Z6TNR

open PathJoinMonoid

theorem PathJoinMonoid.T15_example_5_2_alternating_chain (k : Nat) :
    mpow ⟨-1, 0, 0, 0⟩ (k + 1) = ⟨if k % 2 = 0 then -1 else 1, 0, 0, 0⟩ := by sorry
