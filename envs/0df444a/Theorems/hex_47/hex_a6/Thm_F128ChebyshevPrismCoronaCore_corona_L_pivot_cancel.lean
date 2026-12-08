-- Prove2me | Theorems.hex_47.hex_a6.Thm_F128ChebyshevPrismCoronaCore_corona_L_pivot_cancel
-- name    : F128ChebyshevPrismCoronaCore.corona_L_pivot_cancel
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T22:19:52.026955+00:00
-- url     : https://prove2.me/theorems/47a62e71-216a-5a5f-84f1-4b72e50ca67e
-- title:
--   Corona L pivot cancel: 8. Exact pivot cancellation in complete corona L(G o K_m): m*(m*lam + m^2 - 1) - (m^2 - 1)*(lam + m) = lam
-- statement:
--   8. Exact pivot cancellation in complete corona L(G o K_m): m*(m*lam + m^2 - 1) - (m^2 - 1)*(lam + m) = lam.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F128ChebyshevPrismCoronaCore.corona_L_pivot_cancel` from `src/lean/ChebyshevPrismCoronaSNFCore.lean` (`ARR-2026-7RBKBDCJQF911900`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Chebyshev Smith Normal Forms of Path Prisms, Cycle Prisms, and Empty or Complete Coronas Across Adjacency, Laplacian, and Signless Laplacian Matrices", AIRR.SCIENCE record ARR-2026-7RBKBDCJQF911900, https://airr.science/papers/ARR-2026-7RBKBDCJQF911900/ â€” src/lean/ChebyshevPrismCoronaSNFCore.lean#L108-L116

import Definitions.hex_b9.hex_f2.Def_ChebyshevPrismCoronaSNFCore_911900

open F128ChebyshevPrismCoronaCore

theorem F128ChebyshevPrismCoronaCore.corona_L_pivot_cancel (lam m : Int) :
    m * (m * lam + (m * m - 1)) - (m * m - 1) * (lam + m) = lam := by sorry
