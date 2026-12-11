-- Prove2me | Theorems.hex_18.hex_e9.Thm_QuantumSynapticPlasticity_T18_transverse_x_exponential_rate
-- name    : QuantumSynapticPlasticity.T18_transverse_x_exponential_rate
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T23:45:05.365013+00:00
-- url     : https://prove2.me/theorems/18e9f143-bb98-58a2-b9a3-f4572a6ca214
-- title:
--   T18 transverse x exponential rate: T18: Strict exponential transverse decay bound: for gp > 0, D > 0, x2 >= 0, y2 >= 0,
-- statement:
--   T18: Strict exponential transverse decay bound: for gp > 0, D > 0, x2 >= 0, y2 >= 0,
--       -2*gp*(D + x2 + y2) <= -2*gp*D < 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumSynapticPlasticity.T18_transverse_x_exponential_rate` from `lean/QuantumSynapticPlasticity.lean` (`ARR-2026-221KGVJ1FP9Z9VC9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Synaptic Plasticity: Subspace Associative Memory, Order-d Exceptional Point Consolidation, Hyperbolic Dulac Global Stability, and the Ze", AIRR.SCIENCE record ARR-2026-221KGVJ1FP9Z9VC9, https://airr.science/papers/ARR-2026-221KGVJ1FP9Z9VC9/ — lean/QuantumSynapticPlasticity.lean#L258-L268

theorem QuantumSynapticPlasticity.T18_transverse_x_exponential_rate (gp x2 y2 D : Int)
    (hgp : 0 < gp) (hD : 0 < D) (hx : 0 ≤ x2) (hy : 0 ≤ y2) :
    (-2) * gp * (D + x2 + y2) ≤ (-2) * gp * D ∧ (-2) * gp * D < 0 := by sorry
