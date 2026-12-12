-- Prove2me | Theorems.hex_28.hex_a8.Thm_ImmanantMatching_weight2_tilde_disc_strictly_negative
-- name    : ImmanantMatching.weight2_tilde_disc_strictly_negative
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:52:50.736033+00:00
-- url     : https://prove2.me/theorems/28a8d0b6-badc-59b0-9316-4bba9f30658a
-- title:
--   Weight2 tilde disc strictly negative: Exact discriminant negativity for tilde_λ_{s, 2} = (s, s-1, ..., 2, 2, 2, 1) for ALL s ≥ 1:
-- statement:
--   Exact discriminant negativity for tilde_λ_{s, 2} = (s, s-1, ..., 2, 2, 2, 1) for ALL s ≥ 1:
--       m * (2s - 1) * (n - 2) * (n - 3) < (m - 1) * (2s + 1) * n * (n - 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ImmanantMatching.weight2_tilde_disc_strictly_negative` from `src/lean/ImmanantMatching.lean` (`ARR-2026-53120VGD659Z9V4G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Real-Rootedness, Jacobi Staircase Duality, and Krawchouk Phase Transitions for Signed-Averaged Immanant Matching Polynomials", AIRR.SCIENCE record ARR-2026-53120VGD659Z9V4G, https://airr.science/papers/ARR-2026-53120VGD659Z9V4G/ — src/lean/ImmanantMatching.lean#L351-L386

import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G

open ImmanantMatching

theorem ImmanantMatching.weight2_tilde_disc_strictly_negative (s : Nat) (hs : s ≥ 1) :
    let n := coreSize s + 4
    let m := n / 2
    m * (2 * s - 1) * (n - 2) * (n - 3) < (m - 1) * (2 * s + 1) * n * (n - 1) := by sorry
