-- Prove2me | Theorems.hex_44.hex_34.Thm_NDLSpread_diameter2_master_spread_identity
-- name    : NDLSpread.diameter2_master_spread_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T14:14:24.411958+00:00
-- url     : https://prove2.me/theorems/4434275e-8da0-5bb6-9c7f-6e8db81ff9a3
-- title:
--   Diameter2 master spread identity: Theorem 2 (Master Diameter-2 Spread Identity in Cleared Denominators):
-- statement:
--   Theorem 2 (Master Diameter-2 Spread Identity in Cleared Denominators):
--   Given `E2_minus_1 = (d2 - M)^2 + (dn - M)^2 + Bulk` and the exact Kantorovich diameter-2
--   identity `8 * E2_minus_1 = M^2 + 16 * R - 16 * S_def - 12 * Dir`, we obtain:
--     `4 * (dn - d2)^2 = M^2 + 16 * R - 4 * (dn + d2 - 2 * M)^2 - 8 * Bulk - 16 * S_def - 12 * Dir`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NDLSpread.diameter2_master_spread_identity` from `src/lean/NDLSpreadAndKyFanCore.lean` (`ARR-2026-3WRZAWK3GB931ARP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Universal Spectral Spread 1/2 for Diameter-2 Graphs, Spectral Concentration Circles, and Ky Fan Partial-Sum Laws for the Normalized Distance Laplacian", AIRR.SCIENCE record ARR-2026-3WRZAWK3GB931ARP, https://airr.science/papers/ARR-2026-3WRZAWK3GB931ARP/ (DOI: 10.5281/zenodo.24731652) â€” src/lean/NDLSpreadAndKyFanCore.lean#L72-L87

import Definitions.hex_93.hex_38.Def_NDLSpreadAndKyFanCore_931ARP

open NDLSpread

theorem NDLSpread.diameter2_master_spread_identity (d2 dn M Bulk E2m1 R Sdef Dir : Int)
    (hSpec : E2m1 = (d2 - M) * (d2 - M) + (dn - M) * (dn - M) + Bulk)
    (hKant : 8 * E2m1 = M * M + 16 * R - 16 * Sdef - 12 * Dir) :
    4 * ((dn - d2) * (dn - d2)) =
      M * M + 16 * R
      - 4 * ((dn + d2 - 2 * M) * (dn + d2 - 2 * M))
      - 8 * Bulk - 16 * Sdef - 12 * Dir := by sorry
