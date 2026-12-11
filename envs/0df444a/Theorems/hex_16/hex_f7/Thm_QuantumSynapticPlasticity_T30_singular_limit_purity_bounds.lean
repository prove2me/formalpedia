-- Prove2me | Theorems.hex_16.hex_f7.Thm_QuantumSynapticPlasticity_T30_singular_limit_purity_bounds
-- name    : QuantumSynapticPlasticity.T30_singular_limit_purity_bounds
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T23:46:23.00303+00:00
-- url     : https://prove2.me/theorems/16f79b46-f94b-546e-bd6d-2740cc5f9cd3
-- title:
--   T30 singular limit purity bounds: T30: Exact singular limit purity P(0+) = 1/2 + alpha^2/(8*omega^2) lies strictly in (1/2, 1)
-- statement:
--   T30: Exact singular limit purity P(0+) = 1/2 + alpha^2/(8*omega^2) lies strictly in (1/2, 1)
--       whenever 2*omega > alpha > 0 (so 4*omega^2 > alpha^2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumSynapticPlasticity.T30_singular_limit_purity_bounds` from `lean/QuantumSynapticPlasticity.lean` (`ARR-2026-221KGVJ1FP9Z9VC9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Synaptic Plasticity: Subspace Associative Memory, Order-d Exceptional Point Consolidation, Hyperbolic Dulac Global Stability, and the Ze", AIRR.SCIENCE record ARR-2026-221KGVJ1FP9Z9VC9, https://airr.science/papers/ARR-2026-221KGVJ1FP9Z9VC9/ — lean/QuantumSynapticPlasticity.lean#L415-L421

theorem QuantumSynapticPlasticity.T30_singular_limit_purity_bounds (a w : Int) (ha : 0 < a) (hpt : a < 2 * w) :
    4 * (w * w) < 4 * (w * w) + a * a ∧ 4 * (w * w) + a * a < 8 * (w * w) := by sorry
