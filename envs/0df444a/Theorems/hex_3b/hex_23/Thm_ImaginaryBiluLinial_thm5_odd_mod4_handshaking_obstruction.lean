-- Prove2me | Theorems.hex_3b.hex_23.Thm_ImaginaryBiluLinial_thm5_odd_mod4_handshaking_obstruction
-- name    : ImaginaryBiluLinial.thm5_odd_mod4_handshaking_obstruction
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T18:26:02.358484+00:00
-- url     : https://prove2.me/theorems/3b238058-1a37-50b9-8c1f-b4f239ca8e94
-- title:
--   Thm5 odd mod4 handshaking obstruction: Theorem 5 (Odd `n = 4*k + 3` Real Handshaking Obstruction)
-- statement:
--   Theorem 5 (Odd `n = 4*k + 3` Real Handshaking Obstruction).
--     For every integer `k`, `(4*k + 3) * (2*k + 1)` is odd (remainder `1 mod 2`), so no
--     `(2*k + 1)`-regular subgraph exists on `4*k + 3` vertices; hence `A*1 = 0` is impossible
--     over `R` on `K_{4k+3}`, strictly forcing `rho_R(K_{4k+3}) > sqrt(4*k + 3)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ImaginaryBiluLinial.thm5_odd_mod4_handshaking_obstruction` from `src/lean/ImaginaryBiluLinialCore.lean` (`ARR-2026-6Y8RXZETTK8HTT8B`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Parity-Refined Spectral-Radius Floors, Four-Class Mod-4 Duality Between {+-1} and {+-i} Connections, and the Complex Rescue of Bilu-Linial", AIRR.SCIENCE record ARR-2026-6Y8RXZETTK8HTT8B, https://airr.science/papers/ARR-2026-6Y8RXZETTK8HTT8B/ (DOI: 10.5281/zenodo.24731769) â€” src/lean/ImaginaryBiluLinialCore.lean#L114-L129

import Definitions.hex_84.hex_ee.Def_ImaginaryBiluLinialCore_8HTT8B

open ImaginaryBiluLinial ImaginaryBiluLinial.ZGauss ImaginaryBiluLinial.SkewAlg

theorem ImaginaryBiluLinial.thm5_odd_mod4_handshaking_obstruction (k : Int) :
    ((4 * k + 3) * (2 * k + 1)) % 2 = 1 := by sorry
