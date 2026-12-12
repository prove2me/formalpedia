-- Prove2me | Theorems.hex_10.hex_6b.Thm_ImmanantMatching_frobenius_gamma12_twoCol
-- name    : ImmanantMatching.frobenius_gamma12_twoCol
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:52:02.706121+00:00
-- url     : https://prove2.me/theorems/106b9675-ae18-5246-9554-322db1ae1476
-- title:
--   Frobenius gamma12 two Col (ARR-2026-53120VGD659Z9V4G)
-- statement:
--   Formalized theorem `ImmanantMatching.frobenius_gamma12_twoCol` from **Exact Real-Rootedness, Jacobi Staircase Duality, and Krawchouk Phase Transitions for Signed-Averaged Immanant Matching Polynomials** (`ARR-2026-53120VGD659Z9V4G`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/ImmanantMatching.lean` (`ARR-2026-53120VGD659Z9V4G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Real-Rootedness, Jacobi Staircase Duality, and Krawchouk Phase Transitions for Signed-Averaged Immanant Matching Polynomials", AIRR.SCIENCE record ARR-2026-53120VGD659Z9V4G, https://airr.science/papers/ARR-2026-53120VGD659Z9V4G/ — src/lean/ImmanantMatching.lean#L493-L500

import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G

open ImmanantMatching

theorem ImmanantMatching.frobenius_gamma12_twoCol (n : Int) :
    let twoC1 := -((n - 1) * (n - 4))
    let sixC2 := (n - 3) * (n - 2) * (2 * n - 5) + 6
    (-twoC1 * n = (n - 4) * (n * (n - 1))) ∧
      (twoC1 ^ 2 - 2 * sixC2 + 4 * n * (n - 1) =
        ((n - 6) ^ 2 + (n - 4)) * (n - 1) * (n - 2)) := by sorry
