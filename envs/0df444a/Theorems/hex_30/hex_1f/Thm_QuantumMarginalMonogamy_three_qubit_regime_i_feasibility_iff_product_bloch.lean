-- Prove2me | Theorems.hex_30.hex_1f.Thm_QuantumMarginalMonogamy_three_qubit_regime_i_feasibility_iff_product_bloch
-- name    : QuantumMarginalMonogamy.three_qubit_regime_i_feasibility_iff_product_bloch
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:01:34.504118+00:00
-- url     : https://prove2.me/theorems/301f8ff5-a4a7-5528-9f8c-a2c0c287ba66
-- title:
--   Three qubit regime i feasibility iff product bloch: Theorem 2.1(f): Exact Regime I / Regime II phase-transition boundary equivalence
-- statement:
--   Theorem 2.1(f): Exact Regime I / Regime II phase-transition boundary equivalence
--       qB * qC <= s^2 * (qB + qC - qA)  <=>  (rB * rC)^2 <= (s * rA)^2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumMarginalMonogamy.three_qubit_regime_i_feasibility_iff_product_bloch` from `src/lean/QuantumMarginalMonogamy.lean` (`ARR-2026-4NKM0KEQFD8NZR4H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Multipartite Quantum Marginal, Shadow-Inequality, and Entanglement-Monogamy Geometry", AIRR.SCIENCE record ARR-2026-4NKM0KEQFD8NZR4H, https://airr.science/papers/ARR-2026-4NKM0KEQFD8NZR4H/ — src/lean/QuantumMarginalMonogamy.lean#L194-L201

import Definitions.hex_3c.hex_92.Def_QuantumMarginalMonogamy_8NZR4H

open QuantumMarginalMonogamy

theorem QuantumMarginalMonogamy.three_qubit_regime_i_feasibility_iff_product_bloch (s rA rB rC : Int) :
    let qA := s ^ 2 - rA ^ 2
    let qB := s ^ 2 - rB ^ 2
    let qC := s ^ 2 - rC ^ 2
    s ^ 2 * (qB + qC - qA) - qB * qC = (s * rA) ^ 2 - (rB * rC) ^ 2 := by sorry
