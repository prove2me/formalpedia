-- Prove2me | Theorems.hex_17.hex_da.Thm_NDLSpread_diameter2_spread_ceiling_and_stability
-- name    : NDLSpread.diameter2_spread_ceiling_and_stability
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T14:15:04.243397+00:00
-- url     : https://prove2.me/theorems/17dae26c-083a-54d3-8fe2-5127e72b4626
-- title:
--   Diameter2 spread ceiling and stability: Theorem 3 (Unconditional Diameter-2 Spread Ceiling & Four-Fold Stability Core):
-- statement:
--   Theorem 3 (Unconditional Diameter-2 Spread Ceiling & Four-Fold Stability Core):
--   Under the hypotheses of Theorem 2 with `Bulk >= 0`, `Sdef >= 0`, `Dir >= 0`:
--     1. `4 * (dn - d2)^2 <= M^2 + 16 * R` (spread <= sqrt(1/4 + 4*R)).
--     2. If `M^2 - 4 * (dn - d2)^2 <= 4 * M * eps` (corresponding to `dn - d2 >= 1/2 - eps`),
--        setting `Delta := 4 * M * eps + 16 * R`, all four deficit terms satisfy:
--        `4 * (dn + d2 - 2*M)^2 + 8 * Bulk + 16 * Sdef + 12 * Dir <= Delta`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NDLSpread.diameter2_spread_ceiling_and_stability` from `src/lean/NDLSpreadAndKyFanCore.lean` (`ARR-2026-3WRZAWK3GB931ARP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Universal Spectral Spread 1/2 for Diameter-2 Graphs, Spectral Concentration Circles, and Ky Fan Partial-Sum Laws for the Normalized Distance Laplacian", AIRR.SCIENCE record ARR-2026-3WRZAWK3GB931ARP, https://airr.science/papers/ARR-2026-3WRZAWK3GB931ARP/ (DOI: 10.5281/zenodo.24731652) â€” src/lean/NDLSpreadAndKyFanCore.lean#L89-L110

import Definitions.hex_93.hex_38.Def_NDLSpreadAndKyFanCore_931ARP

open NDLSpread

theorem NDLSpread.diameter2_spread_ceiling_and_stability (d2 dn M Bulk E2m1 R Sdef Dir eps : Int)
    (hBulk : 0 ≤ Bulk) (hSdef : 0 ≤ Sdef) (hDir : 0 ≤ Dir)
    (hSpec : E2m1 = (d2 - M) * (d2 - M) + (dn - M) * (dn - M) + Bulk)
    (hKant : 8 * E2m1 = M * M + 16 * R - 16 * Sdef - 12 * Dir) :
    4 * ((dn - d2) * (dn - d2)) ≤ M * M + 16 * R ∧
      (M * M - 4 * ((dn - d2) * (dn - d2)) ≤ 4 * M * eps →
        4 * ((dn + d2 - 2 * M) * (dn + d2 - 2 * M)) + 8 * Bulk + 16 * Sdef + 12 * Dir ≤
          4 * M * eps + 16 * R) := by sorry
