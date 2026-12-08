-- Prove2me | Theorems.hex_2b.hex_60.Thm_FrontierF135_halved_dist_rank_nullity
-- name    : FrontierF135.halved_dist_rank_nullity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T21:26:01.196308+00:00
-- url     : https://prove2.me/theorems/2b607365-97bf-5708-a300-e0e6f1a20ab8
-- title:
--   Halved dist rank nullity: 2. Halved cube distance rank-nullity balance for d >= 3: (d + 1) + (2^(d-1) - d - 1) = 2^(d-1)
-- statement:
--   2. Halved cube distance rank-nullity balance for d >= 3: (d + 1) + (2^(d-1) - d - 1) = 2^(d-1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FrontierF135.halved_dist_rank_nullity` from `src/lean/HalvedFoldedCubesSNFCore.lean` (`ARR-2026-5RDX85B6MX8MXRD6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Halved Hypercubes 1/2 Q_d and Folded Hypercubes FQ_d: Exponential Nullity Collapse vs. Closed-Form Walsh-Hadamard Nonsingularity", AIRR.SCIENCE record ARR-2026-5RDX85B6MX8MXRD6, https://airr.science/papers/ARR-2026-5RDX85B6MX8MXRD6/ â€” src/lean/HalvedFoldedCubesSNFCore.lean#L21-L22

theorem FrontierF135.halved_dist_rank_nullity (d N : Nat) (h : d + 1 ≤ N) :
    (d + 1) + (N - d - 1) = N := by sorry
