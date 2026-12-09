-- Prove2me | Theorems.hex_22.hex_a4.Thm_TwoPathSNFCycleSquare_thm3_cycle_square_lag2_interior_and_origin
-- name    : TwoPathSNFCycleSquare.thm3_cycle_square_lag2_interior_and_origin
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T18:29:15.666597+00:00
-- url     : https://prove2.me/theorems/22a45c65-345b-5959-b26f-b3f1425e2d6b
-- title:
--   Thm3 cycle square lag2 interior and origin: Universal vanishing of the lag-2 circulant second difference `Δ_2(n, r)` on the entire
-- statement:
--   Universal vanishing of the lag-2 circulant second difference `Δ_2(n, r)` on the entire
--   interior ramp `2 ≤ r` with `r + 2 ≤ n / 2` (for ALL `n ≥ 8`), plus exact evaluations at
--   `r = 0` (`+2`) and `r = 1` (`+1`) for ALL `n ≥ 6`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TwoPathSNFCycleSquare.thm3_cycle_square_lag2_interior_and_origin` from `src/lean/TwoPathSNFCycleSquareCore.lean` (`ARR-2026-5Q81NFMHXH8CY991`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Graham-Lovasz Inverse, Smith Normal Form Collapse, and Mod-4/Mod-12 Circulant Inertia Dichotomy for Distance Matrices of 2-Paths P_n^2 and Cycle Squares C", AIRR.SCIENCE record ARR-2026-5Q81NFMHXH8CY991, https://airr.science/papers/ARR-2026-5Q81NFMHXH8CY991/ â€” src/lean/TwoPathSNFCycleSquareCore.lean#L179-L228

import Definitions.hex_99.hex_b3.Def_TwoPathSNFCycleSquareCore_8CY991

open TwoPathSNFCycleSquare

theorem TwoPathSNFCycleSquare.thm3_cycle_square_lag2_interior_and_origin :
    (∀ n : Nat, n ≥ 6 → delta2C n 0 = 2 ∧ delta2C n 1 = 1) ∧
    (∀ n r : Nat, n ≥ 8 → 2 ≤ r → r + 2 ≤ n / 2 → delta2C n r = 0) := by sorry
