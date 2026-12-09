-- Prove2me | Theorems.hex_29.hex_dd.Thm_PolyReconfigCore_legendre_k2_cancel_and_parity
-- name    : PolyReconfigCore.legendre_k2_cancel_and_parity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T23:19:12.158059+00:00
-- url     : https://prove2.me/theorems/29dd1d5d-67aa-5e99-9a57-36d0c29dad2e
-- title:
--   Legendre k2 cancel and parity: Theorem 4 (Universal Theorem 1.6 k=2 r^2-Cancellation & Legendre Parity):
-- statement:
--   Theorem 4 (Universal Theorem 1.6 k=2 r^2-Cancellation & Legendre Parity):
--       For ALL r, s, x : Int:
--         (a) (1 - r^2) + r * (r - s) = 1 - r * s (exact r^2 cancellation);
--         (b) 2*P_2(-x) = 2*P_2(x) (even) and 2*P_3(-x) = -(2*P_3(x)) (odd)!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PolyReconfigCore.legendre_k2_cancel_and_parity` from `lean/PolyReconfigCore.lean` (`ARR-2026-2FNF76TQBF8W0SRK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Exact-Rational Polynomial Decomposition, Discrete Tomography Switch, and Legendre Cross-Polytope Coupling Certificates", AIRR.SCIENCE record ARR-2026-2FNF76TQBF8W0SRK, https://airr.science/papers/ARR-2026-2FNF76TQBF8W0SRK/ (DOI: 10.5281/zenodo.24645616) â€” lean/PolyReconfigCore.lean#L122-L133

import Definitions.hex_cc.hex_32.Def_PolyReconfigCore_8W0SRK

open PolyReconfigCore

theorem PolyReconfigCore.legendre_k2_cancel_and_parity (r s x : Int) :
    ((1 - r * r) + r * (r - s) = 1 - r * s) ∧
    (3 * ((-x) * (-x)) - 1 = 3 * (x * x) - 1) ∧
    (5 * ((-x) * (-x) * (-x)) - 3 * (-x) = -(5 * (x * x * x) - 3 * x)) := by sorry
