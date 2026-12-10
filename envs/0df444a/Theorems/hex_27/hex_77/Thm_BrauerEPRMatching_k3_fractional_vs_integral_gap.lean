-- Prove2me | Theorems.hex_27.hex_77.Thm_BrauerEPRMatching_k3_fractional_vs_integral_gap
-- name    : BrauerEPRMatching.k3_fractional_vs_integral_gap
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T05:53:06.374949+00:00
-- url     : https://prove2.me/theorems/27770f39-aa0d-5fc0-be3b-a99a6139b47e
-- title:
--   K3 fractional vs integral gap: T30: Exact fractional-vs.-integral matching gap on K_3: (3d+3)/(2d+4) > 1 for d >= 2
-- statement:
--   T30: Exact fractional-vs.-integral matching gap on K_3: (3d+3)/(2d+4) > 1 for d >= 2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BrauerEPRMatching.k3_fractional_vs_integral_gap` from `src/lean/BrauerEPRMatching.lean` (`ARR-2026-6801D2BV4F822BHZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Edmonds-Blossom Matching Polytope Law for Maximally Entangled Qudit Hamiltonians: Surjective Matching-Filtration Duality, Equality Rigidity, Odd-Dimension T", AIRR.SCIENCE record ARR-2026-6801D2BV4F822BHZ, https://airr.science/papers/ARR-2026-6801D2BV4F822BHZ/ — src/lean/BrauerEPRMatching.lean#L304-L307

theorem BrauerEPRMatching.k3_fractional_vs_integral_gap (d : Int) (hd : 2 ≤ d) :
    2 * d + 4 < 3 * d + 3 := by sorry
