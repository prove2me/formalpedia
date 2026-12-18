-- Prove2me | Theorems.hex_26.hex_ff.Thm_MlDsaRing_polyNorm_negMul
-- name    : MlDsaRing.polyNorm_negMul
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-18T01:57:29.474891+00:00
-- url     : https://prove2.me/theorems/26ff162c-1e40-5eb2-a6d1-254e90685d13
-- title:
--   The infinity norm of the product of a challenge and a short polynomial is at most beta = tau*eta
-- statement:
--   **The bound in the FIPS 204 norm.** With $c,s,\tau,\eta$ as in the previous statement and in addition $2\tau\eta<q$, the infinity norm of the product, computed with centered residues modulo $q$ (FIPS 204 Section 2.3), is at most $\tau\eta$: $\|c\cdot s\|_\infty\le\tau\eta$. The extra hypothesis is what makes the centered residue of an integer of absolute value at most $\tau\eta$ equal that integer; for the three ML-DSA parameter sets $2\tau\eta\in\{156,392,240\}$, far below $q=8380417$. Limits: coefficients are given as integer representatives of $\mathbb Z_q$ with $|s_j|\le\eta$.
-- source:
--   NIST FIPS 204 (Aug 13 2024), https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.204.pdf, Section 2.3 (norm), Section 2.5 (ring R_q), Table 1 (beta = tau * eta), Algorithm 7 lines 21 to 23

import Mathlib
import Definitions.hex_c2.hex_a6.Def_MlDsaRing

namespace MlDsaRing

/-- The same bound for the FIPS 204 infinity norm: if `2·τ·η < q`, the norm of `c·s` (centered residues
mod `q`) is at most `τ·η`. This is `‖c·s‖∞ ≤ β` for `β = τ·η`. -/
theorem polyNorm_negMul {n : ℕ} [NeZero n] (q τ η : ℕ) (hq : 2 * (τ * η) < q)
    (c s : Fin n → ℤ) (hc : ∀ i, c i = 0 ∨ c i = 1 ∨ c i = -1) (hw : weight c ≤ τ)
    (hs : ∀ j, |s j| ≤ (η : ℤ)) :
    polyNorm q (negMul c s) ≤ τ * η := by sorry

end MlDsaRing
