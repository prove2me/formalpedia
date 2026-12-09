-- Prove2me | Theorems.hex_21.hex_25.Thm_NDLSpread_cert_spread_constants_and_finite_n
-- name    : NDLSpread.cert_spread_constants_and_finite_n
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T14:14:13.830273+00:00
-- url     : https://prove2.me/theorems/21254d4c-9f2f-542a-89f8-fac853b8fd98
-- title:
--   Cert spread constants and finite n: Theorem 10 (Exact Zero-Axiom Certificates for Global Spread `(1 + 2*sqrt(2))/3 < 4/3`,
-- statement:
--   Theorem 10 (Exact Zero-Axiom Certificates for Global Spread `(1 + 2*sqrt(2))/3 < 4/3`,
--   Diameter-3 Aspect-Ratio Spread `sqrt(2/3) < 5/6`, and Finite-Order `n = 3..6` Maxima):
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NDLSpread.cert_spread_constants_and_finite_n` from `src/lean/NDLSpreadAndKyFanCore.lean` (`ARR-2026-3WRZAWK3GB931ARP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Universal Spectral Spread 1/2 for Diameter-2 Graphs, Spectral Concentration Circles, and Ky Fan Partial-Sum Laws for the Normalized Distance Laplacian", AIRR.SCIENCE record ARR-2026-3WRZAWK3GB931ARP, https://airr.science/papers/ARR-2026-3WRZAWK3GB931ARP/ (DOI: 10.5281/zenodo.24731652) â€” src/lean/NDLSpreadAndKyFanCore.lean#L375-L393

import Definitions.hex_93.hex_38.Def_NDLSpreadAndKyFanCore_931ARP

open NDLSpread

theorem NDLSpread.cert_spread_constants_and_finite_n :
    -- (1 + 2*sqrt(2))/3 in (1.276142, 1.276143) < 4/3 = 1.333333...
    (3 * 1276142 - 1000000) ^ 2 < 8 * 1000000 ^ 2 ∧
    8 * 1000000 ^ 2 < (3 * 1276143 - 1000000) ^ 2 ∧
    -- Diameter-3 Kantorovich circle sqrt(2/3) < 5/6 (exact: 2/3 = 24/36 < 25/36)
    2 * 36 < 3 * 25 ∧
    -- n=3..6 exact diameter-2 max spreads <= 1/2: 1/3, 1/2, 7/15, 10/21
    2 * 1 < 3 ∧
    2 * 1 = 2 ∧
    2 * 7 < 15 ∧
    2 * 10 < 21 ∧
    -- G_7 = I_3 v (K_2 U K_2): 11/8 - 7/8 = 1/2; G_10 = I_4 v (K_3 U K_3): 4/3 - 5/6 = 1/2
    2 * (11 - 7) = 8 ∧
    2 * (8 - 5) = 6 := by sorry
