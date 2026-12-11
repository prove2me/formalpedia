-- Prove2me | Theorems.hex_02.hex_1f.Thm_QuantumCoherenceGeometry_hadamard_4block_zero_marginal_doubling
-- name    : QuantumCoherenceGeometry.hadamard_4block_zero_marginal_doubling
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:20:37.876533+00:00
-- url     : https://prove2.me/theorems/021f23df-8c42-5400-9d8d-2a718a7b8ad2
-- title:
--   Hadamard 4block zero marginal doubling: Theorem 23 (Thm 6.1a): Exact 4-block zero-marginal L^1 doubling lemma behind
-- statement:
--   Theorem 23 (Thm 6.1a): Exact 4-block zero-marginal L^1 doubling lemma behind
--       the universal CPTP Hadamard-pinched floor ||rho_SC - tau x sigma_C||_1 >= 4*delta:
--       zero row/column/total sums with a <= -delta < 0 force |a| + |b| + |c| + |d| >= 4*delta > 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumCoherenceGeometry.hadamard_4block_zero_marginal_doubling` from `src/lean/QuantumCoherenceGeometry.lean` (`ARR-2026-4JA8XQYJN39N6VKB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Coherence Resource-Theory Geometry: Conference-Matrix MIO/DIO l1-Amplification Laws, Real-vs.-Complex Separations, 1-vs.-0 DIO/SIO Distillation Ga", AIRR.SCIENCE record ARR-2026-4JA8XQYJN39N6VKB, https://airr.science/papers/ARR-2026-4JA8XQYJN39N6VKB/ — src/lean/QuantumCoherenceGeometry.lean#L472-L487

theorem QuantumCoherenceGeometry.hadamard_4block_zero_marginal_doubling (delta a b c d : Int)
    (hdelta : 0 < delta)
    (h1 : a ≤ -delta)
    (hrow : a + b = 0)
    (hcol : a + c = 0)
    (hcomp : a + b + c + d = 0) :
    delta ≤ -a ∧
    delta ≤ b ∧
    delta ≤ c ∧
    delta ≤ -d ∧
    4 * delta ≤ (-a) + b + c + (-d) ∧
    0 < (-a) + b + c + (-d) := by sorry
