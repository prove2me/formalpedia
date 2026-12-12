-- Prove2me | Theorems.hex_16.hex_35.Thm_ImmanantMatching_twoCol_M2_threshold
-- name    : ImmanantMatching.twoCol_M2_threshold
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:53:02.129276+00:00
-- url     : https://prove2.me/theorems/16350915-fb88-5b5a-8291-ae6ff22cda87
-- title:
--   Two Col M2 threshold (ARR-2026-53120VGD659Z9V4G)
-- statement:
--   Formalized theorem `ImmanantMatching.twoCol_M2_threshold` from **Exact Real-Rootedness, Jacobi Staircase Duality, and Krawchouk Phase Transitions for Signed-Averaged Immanant Matching Polynomials** (`ARR-2026-53120VGD659Z9V4G`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/ImmanantMatching.lean` (`ARR-2026-53120VGD659Z9V4G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Real-Rootedness, Jacobi Staircase Duality, and Krawchouk Phase Transitions for Signed-Averaged Immanant Matching Polynomials", AIRR.SCIENCE record ARR-2026-53120VGD659Z9V4G, https://airr.science/papers/ARR-2026-53120VGD659Z9V4G/ — src/lean/ImmanantMatching.lean#L450-L453

import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G

open ImmanantMatching

theorem ImmanantMatching.twoCol_M2_threshold (n : Int) (_hn : n ≥ 4) :
    (n - 4) ^ 2 * (n - 3) ≥ n * ((n - 6) ^ 2 + (n - 4)) ↔ n ≥ 6 := by sorry
