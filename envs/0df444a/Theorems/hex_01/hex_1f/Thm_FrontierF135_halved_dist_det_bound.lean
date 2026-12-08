-- Prove2me | Theorems.hex_01.hex_1f.Thm_FrontierF135_halved_dist_det_bound
-- name    : FrontierF135.halved_dist_det_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T21:27:26.686927+00:00
-- url     : https://prove2.me/theorems/011f9993-2554-51ba-9cfb-e4d2943ad2aa
-- title:
--   Halved dist det bound: 3. Halved cube distance invariant product matches d: 1 * d = d
-- statement:
--   3. Halved cube distance invariant product matches d: 1 * d = d.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FrontierF135.halved_dist_det_bound` from `src/lean/HalvedFoldedCubesSNFCore.lean` (`ARR-2026-5RDX85B6MX8MXRD6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Halved Hypercubes 1/2 Q_d and Folded Hypercubes FQ_d: Exponential Nullity Collapse vs. Closed-Form Walsh-Hadamard Nonsingularity", AIRR.SCIENCE record ARR-2026-5RDX85B6MX8MXRD6, https://airr.science/papers/ARR-2026-5RDX85B6MX8MXRD6/ â€” src/lean/HalvedFoldedCubesSNFCore.lean#L25-L37

theorem FrontierF135.halved_dist_det_bound (d : Nat) (hd : 3 ≤ d) :
    d + 1 ≤ 2 ^ (d - 1) := by sorry
