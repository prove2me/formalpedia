-- Prove2me | Theorems.hex_36.hex_dd.Thm_ImmanantMatching_kraw2_binomial_identity
-- name    : ImmanantMatching.kraw2_binomial_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:50:38.17446+00:00
-- url     : https://prove2.me/theorems/36dd9097-bc16-5c28-a880-0eead4672fc8
-- title:
--   Kraw2 binomial identity (ARR-2026-53120VGD659Z9V4G)
-- statement:
--   Formalized theorem `ImmanantMatching.kraw2_binomial_identity` from **Exact Real-Rootedness, Jacobi Staircase Duality, and Krawchouk Phase Transitions for Signed-Averaged Immanant Matching Polynomials** (`ARR-2026-53120VGD659Z9V4G`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/ImmanantMatching.lean` (`ARR-2026-53120VGD659Z9V4G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Real-Rootedness, Jacobi Staircase Duality, and Krawchouk Phase Transitions for Signed-Averaged Immanant Matching Polynomials", AIRR.SCIENCE record ARR-2026-53120VGD659Z9V4G, https://airr.science/papers/ARR-2026-53120VGD659Z9V4G/ — src/lean/ImmanantMatching.lean#L399-L402

import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G

open ImmanantMatching

theorem ImmanantMatching.kraw2_binomial_identity (N k : Int) :
    (N - k) * (N - k - 1) - 2 * k * (N - k) + k * (k - 1) = kraw2Scaled N k := by sorry
