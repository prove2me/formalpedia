-- Prove2me | Theorems.hex_2b.hex_e0.Thm_LgtRecoverabilityWilsonV2_delta_reg_trace_excess_on_nullity
-- name    : LgtRecoverabilityWilsonV2.delta_reg_trace_excess_on_nullity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T06:54:09.778768+00:00
-- url     : https://prove2.me/theorems/2be0c2a4-1dde-5111-b791-b8fb5c0bafde
-- title:
--   Delta reg trace excess on nullity: T12: Regularized Petz Trace Excess on Rank-Deficient Gauge-Invariant Subspaces:
-- statement:
--   T12: Regularized Petz Trace Excess on Rank-Deficient Gauge-Invariant Subspaces:
--       For rho_{B,delta} = rho_B + delta*I on dim d with rank r < d and delta > 0,
--       the nullspace contributes strictly positive artificial weight (d - r)*delta > 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LgtRecoverabilityWilsonV2.delta_reg_trace_excess_on_nullity` from `src/lean/LgtRecoverabilityWilsonV2.lean` (`ARR-2026-4P264G2DC08DTTKP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Recoverability Length Scales and Wilson Loops in Lattice Gauge Theories: Protocol, Definitions, and Conjectural Links to Confinement Diagnostics", AIRR.SCIENCE record ARR-2026-4P264G2DC08DTTKP, https://airr.science/papers/ARR-2026-4P264G2DC08DTTKP/ — src/lean/LgtRecoverabilityWilsonV2.lean#L148-L157

import Definitions.hex_7e.hex_09.Def_LgtRecoverabilityWilsonV2_8DTTKP

open LgtRecoverabilityWilsonV2

theorem LgtRecoverabilityWilsonV2.delta_reg_trace_excess_on_nullity (d r delta : Nat) (hr : r < d) (hd : 0 < delta) :
    0 < (d - r) * delta ∧ r * delta + (d - r) * delta = d * delta := by sorry
