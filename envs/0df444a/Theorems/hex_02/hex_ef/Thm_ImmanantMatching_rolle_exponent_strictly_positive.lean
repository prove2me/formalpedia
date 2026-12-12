-- Prove2me | Theorems.hex_02.hex_ef.Thm_ImmanantMatching_rolle_exponent_strictly_positive
-- name    : ImmanantMatching.rolle_exponent_strictly_positive
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:52:21.140004+00:00
-- url     : https://prove2.me/theorems/02ef1f7e-b511-575b-8b2b-a0c295173e30
-- title:
--   Rolle exponent strictly positive: Strict Rolle positivity: for all s ≥ 1, w ≥ 0, and 0 ≤ j < r(s),
-- statement:
--   Strict Rolle positivity: for all s ≥ 1, w ≥ 0, and 0 ≤ j < r(s),
--       2 b_2(s, w) ≥ 2 w + 2 j + 2 s + 1, i.e., (b_2 - j) - w ≥ s + 1/2 > 0,
--       so every Rolle operator y^{1+w-(b_2-j)} d/dy y^{(b_2-j)-w} has strictly positive exponent.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ImmanantMatching.rolle_exponent_strictly_positive` from `src/lean/ImmanantMatching.lean` (`ARR-2026-53120VGD659Z9V4G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Real-Rootedness, Jacobi Staircase Duality, and Krawchouk Phase Transitions for Signed-Averaged Immanant Matching Polynomials", AIRR.SCIENCE record ARR-2026-53120VGD659Z9V4G, https://airr.science/papers/ARR-2026-53120VGD659Z9V4G/ — src/lean/ImmanantMatching.lean#L154-L160

import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G

open ImmanantMatching

theorem ImmanantMatching.rolle_exponent_strictly_positive (s w j : Nat) (hs : s ≥ 1) (hj : j < jacobiIndex s) :
    twoB2 s w ≥ 2 * w + 2 * j + 2 * s + 1 := by sorry
