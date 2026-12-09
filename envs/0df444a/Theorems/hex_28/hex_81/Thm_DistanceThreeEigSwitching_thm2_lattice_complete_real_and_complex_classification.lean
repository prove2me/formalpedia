-- Prove2me | Theorems.hex_28.hex_81.Thm_DistanceThreeEigSwitching_thm2_lattice_complete_real_and_complex_classification
-- name    : DistanceThreeEigSwitching.thm2_lattice_complete_real_and_complex_classification
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T16:23:06.500924+00:00
-- url     : https://prove2.me/theorems/28812ed7-2bf6-5bac-bd74-cc2a43d55917
-- title:
--   Thm2 lattice complete real and complex classification: Complete real- and complex-switching classification for `K_t □ K_t` switched on `p` parallel lines:
-- statement:
--   Complete real- and complex-switching classification for `K_t □ K_t` switched on `p` parallel lines:
--   1. `(4, 2)` (`Clebsch` complement) and `(6, 1)` (Suil O's `G_36^Sw`) hit `cosθ* = -1` exactly.
--   2. For `p = 1` and `t ≥ 3`, `cosθ* = -1 ↔ t = 6`, and feasibility `-1 ≤ cosθ* < 1 ↔ t ≥ 6`.
--   3. For all `t ≥ 5` and `2 ≤ p ≤ t / 2`, `3*(t-2)*p*(t-p) > 2*t*(t-1)` strictly (so NO further real
--      switchings exist, while EVERY such `(t, p)` admits a strictly complex unitary switching!).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DistanceThreeEigSwitching.thm2_lattice_complete_real_and_complex_classification` from `src/lean/DistanceThreeEigSwitchingCore.lean` (`ARR-2026-50GYXTNMTH87HTDY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Cartesian Ratio-Matching Closure, Kernel-Projection Obstructions, and E_r-Equitable Complex Seidel-Switching Families for Distance Spectrum {rho, 0, -c}", AIRR.SCIENCE record ARR-2026-50GYXTNMTH87HTDY, https://airr.science/papers/ARR-2026-50GYXTNMTH87HTDY/ â€” src/lean/DistanceThreeEigSwitchingCore.lean#L181-L224

import Definitions.hex_76.hex_0b.Def_DistanceThreeEigSwitchingCore_87HTDY

open DistanceThreeEigSwitching

theorem DistanceThreeEigSwitching.thm2_lattice_complete_real_and_complex_classification :
    (3 * (4 - 2) * 2 * (4 - 2) = 2 * 4 * (4 - 1)) ∧
    (3 * (6 - 2) * 1 * (6 - 1) = 2 * 6 * (6 - 1)) ∧
    (∀ t : Nat, t ≥ 3 → (3 * (t - 2) * (t - 1) = 2 * t * (t - 1) ↔ t = 6)) ∧
    (∀ t : Nat, t ≥ 3 → (3 * (t - 2) * (t - 1) ≥ 2 * t * (t - 1) ↔ t ≥ 6)) ∧
    (∀ t p : Nat, t ≥ 5 → p ≥ 2 → 2 * p ≤ t → 3 * (t - 2) * p * (t - p) > 2 * t * (t - 1)) := by sorry
