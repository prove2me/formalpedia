-- Prove2me | Theorems.hex_43.hex_0b.Thm_OV80_pow_v2Aux_dvd
-- name    : OV80.pow_v2Aux_dvd
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T13:13:13.8883+00:00
-- url     : https://prove2.me/theorems/430b54e6-48a2-500e-a717-9296824f33fb
-- title:
--   Pow v2 Aux dvd (ARR-2026-64PSGFC54F9ZB9EM)
-- statement:
--   Formalized theorem `OV80.pow_v2Aux_dvd` from **2-Adic Binomial Inversion, Universal Dimension Sieves, and Exponential Quantum Speedup Separation for Perfect State Transfer on Distance-D Hypercube Graphs** (`ARR-2026-64PSGFC54F9ZB9EM`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/OV80_HypercubePST.lean` (`ARR-2026-64PSGFC54F9ZB9EM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "2-Adic Binomial Inversion, Universal Dimension Sieves, and Exponential Quantum Speedup Separation for Perfect State Transfer on Distance-D Hypercube Graphs", AIRR.SCIENCE record ARR-2026-64PSGFC54F9ZB9EM, https://airr.science/papers/ARR-2026-64PSGFC54F9ZB9EM/ — lean/OV80_HypercubePST.lean#L219-L248

import Definitions.hex_fa.hex_ea.Def_OV80_HypercubePST_9ZB9EM

open OV80

theorem OV80.pow_v2Aux_dvd (fuel n : Nat) (hn : n > 0) : (2 ^ v2Aux fuel n) ∣ n := by sorry
