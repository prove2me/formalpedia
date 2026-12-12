-- Prove2me | Theorems.hex_48.hex_af.Thm_ImmanantMatching_kraw2_nonneg_iff
-- name    : ImmanantMatching.kraw2_nonneg_iff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:51:08.510666+00:00
-- url     : https://prove2.me/theorems/48af52ea-2076-5c0a-bca0-371dc4bfc1a0
-- title:
--   Kraw2 nonneg iff (ARR-2026-53120VGD659Z9V4G)
-- statement:
--   Formalized theorem `ImmanantMatching.kraw2_nonneg_iff` from **Exact Real-Rootedness, Jacobi Staircase Duality, and Krawchouk Phase Transitions for Signed-Averaged Immanant Matching Polynomials** (`ARR-2026-53120VGD659Z9V4G`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/ImmanantMatching.lean` (`ARR-2026-53120VGD659Z9V4G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Real-Rootedness, Jacobi Staircase Duality, and Krawchouk Phase Transitions for Signed-Averaged Immanant Matching Polynomials", AIRR.SCIENCE record ARR-2026-53120VGD659Z9V4G, https://airr.science/papers/ARR-2026-53120VGD659Z9V4G/ — src/lean/ImmanantMatching.lean#L422-L423

import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G

open ImmanantMatching

theorem ImmanantMatching.kraw2_nonneg_iff (N k : Int) : kraw2Scaled N k ≥ 0 ↔ (N - 2 * k) ^ 2 ≥ N := by sorry
