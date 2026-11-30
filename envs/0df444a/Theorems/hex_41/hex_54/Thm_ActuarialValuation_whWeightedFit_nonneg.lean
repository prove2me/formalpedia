-- Prove2me | Theorems.hex_41.hex_54.Thm_ActuarialValuation_whWeightedFit_nonneg
-- name    : ActuarialValuation.whWeightedFit_nonneg
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T10:15:19.887039+00:00
-- url     : https://prove2.me/theorems/41545c33-71fd-4685-b0e7-c0215f8a99c4
-- title:
--   Observed crude rates and exposure-weighted fitting: whWeightedFit_nonneg
-- statement:
--   Nonnegative exposure weight gives nonnegative individual fit loss. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived Actuarial mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   w\ge0\Rightarrow F_x\ge0
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 156. Casualty Actuarial Society (1968), Proceedings of the Casualty Actuarial Society Volume LV, Graduation section, https://www.casact.org/sites/default/files/database/proceed_proceed68_1968.pdf; Nels M. Valerius, Notes on Whittaker-Henderson Formula A, Proceedings of the Casualty Actuarial Society LIV (1967), p. 218, https://www.casact.org/sites/default/files/database/proceed_proceed67_67218.pdf. Parent topic: Actuarial graduation of crude mortality estimates, exposure-weighted data fidelity, first and second order finite difference roughness penalties. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.casact.org/sites/default/files/database/proceed_proceed68_1968.pdf

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_1e.hex_c7.Def_actuarial_whWeightedFit

namespace ActuarialValuation

theorem whWeightedFit_nonneg (w g q : ℝ) (hw : 0 ≤ w) : 0 ≤ whWeightedFit w g q := by sorry

end ActuarialValuation
