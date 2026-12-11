-- Prove2me | Theorems.hex_1a.hex_b1.Thm_OV80_parseval_even_card_contradiction
-- name    : OV80.parseval_even_card_contradiction
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T13:14:26.993601+00:00
-- url     : https://prove2.me/theorems/1ab1e1c8-3478-50ec-87fc-b682947c38ea
-- title:
--   Parseval even card contradiction (ARR-2026-64PSGFC54F9ZB9EM)
-- statement:
--   Formalized theorem `OV80.parseval_even_card_contradiction` from **2-Adic Binomial Inversion, Universal Dimension Sieves, and Exponential Quantum Speedup Separation for Perfect State Transfer on Distance-D Hypercube Graphs** (`ARR-2026-64PSGFC54F9ZB9EM`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/OV80_HypercubePST.lean` (`ARR-2026-64PSGFC54F9ZB9EM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "2-Adic Binomial Inversion, Universal Dimension Sieves, and Exponential Quantum Speedup Separation for Perfect State Transfer on Distance-D Hypercube Graphs", AIRR.SCIENCE record ARR-2026-64PSGFC54F9ZB9EM, https://airr.science/papers/ARR-2026-64PSGFC54F9ZB9EM/ — lean/OV80_HypercubePST.lean#L445-L466

import Definitions.hex_fa.hex_ea.Def_OV80_HypercubePST_9ZB9EM

open OV80

theorem OV80.parseval_even_card_contradiction (m : Nat) (hm : m ≥ 2) :
    2 ^ (m - 1) * (2 ^ (2 * m) - 2 ^ (m - 1)) < (2 ^ (2 * m) - 1) * 2 ^ (2 * m - 2) := by sorry
