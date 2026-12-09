-- Prove2me | Theorems.hex_0c.hex_b6.Thm_QuantumFrustration_thm4_popoviciu_gap_monotone_identities
-- name    : QuantumFrustration.thm4_popoviciu_gap_monotone_identities
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T14:34:51.122359+00:00
-- url     : https://prove2.me/theorems/0cb6840f-ad1a-56b5-b110-2cdd42c5288f
-- title:
--   Thm4 popoviciu gap monotone identities
-- statement:
--   Theorem 4: Cleared-denominator Popoviciu lower-bound monotonicity for odd `r >= 3` and `r == 2 (mod 4)` (`r >= 6`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumFrustration.thm4_popoviciu_gap_monotone_identities` from `src/lean/QuantumFrustrationCore.lean` (`ARR-2026-4MMA6CJ0ZY9S9R8C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantum Frustration Capacity of Connection Laplacians: The Hadamard-Fourier Dichotomy on K_{r,r}, Mantel's Theorem for r == 2 (mod 4), and Exact Real-vs-Complex", AIRR.SCIENCE record ARR-2026-4MMA6CJ0ZY9S9R8C, https://airr.science/papers/ARR-2026-4MMA6CJ0ZY9S9R8C/ â€” src/lean/QuantumFrustrationCore.lean#L72-L103

import Definitions.hex_4a.hex_fc.Def_QuantumFrustrationCore_9S9R8C

open QuantumFrustration QuantumFrustration.ZEis QuantumFrustration.ZCyc8

theorem QuantumFrustration.thm4_popoviciu_gap_monotone_identities (r delta : Int)
    (hr : r ≥ 3) :
    (r * r * delta ≥ r * (r - 1) → r * delta ≥ r - 1) ∧
    (r * r * delta ≥ 2 * r * (r - 2) → r * delta ≥ 2 * (r - 2)) := by sorry
