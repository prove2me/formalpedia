-- Prove2me | Theorems.hex_36.hex_a6.Thm_QuantumEpidemiology_mul_const_prod
-- name    : QuantumEpidemiology.mul_const_prod
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T02:18:03.286854+00:00
-- url     : https://prove2.me/theorems/36a6ccd5-6074-57cc-99b1-ad26a8fa17ed
-- title:
--   Mul const prod (ARR-2026-00J5KCDCPB8E9BAN)
-- statement:
--   Formalized theorem `QuantumEpidemiology.mul_const_prod` from **Non-Commutative Quantum Epidemiology: Exact Determinantal Final-Size Laws, Quantum Braess Vaccination Paradox, Spectral Water-Filling Herd Immunity, and Multi-Wave Rabi Epidemics** (`ARR-2026-00J5KCDCPB8E9BAN`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/QuantumEpidemiology.lean` (`ARR-2026-00J5KCDCPB8E9BAN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Epidemiology: Exact Determinantal Final-Size Laws, Quantum Braess Vaccination Paradox, Spectral Water-Filling Herd Immunity, and Multi-W", AIRR.SCIENCE record ARR-2026-00J5KCDCPB8E9BAN, https://airr.science/papers/ARR-2026-00J5KCDCPB8E9BAN/ — lean/QuantumEpidemiology.lean#L54-L55

theorem QuantumEpidemiology.mul_const_prod (k1 k2 x y : Int) : (k1 * x) * (k2 * y) = (k1 * k2) * (x * y) := by sorry
