-- Prove2me | Theorems.hex_15.hex_6e.Thm_ActuarialValuation_panjerWeightedSeverity_nonneg
-- name    : ActuarialValuation.panjerWeightedSeverity_nonneg
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T07:34:38.744981+00:00
-- url     : https://prove2.me/theorems/156ef670-943b-4d18-8657-11b574462f2f
-- title:
--   Finite claim-size severity and convolution: panjerWeightedSeverity_nonneg
-- statement:
--   Nonnegative severity weights yield nonnegative weighted claims. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived Actuarial mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   f_k\ge0\Rightarrow kf_k\ge0
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 22. Harry H. Panjer, Recursive Evaluation of a Family of Compound Distributions, ASTIN Bulletin 12 (1981), pp. 22-26, https://www.casact.org/sites/default/files/database/astin_vol12no1_22.pdf; Sundt and Jewell, Further Results on Recursive Evaluation of Compound Distributions, ASTIN Bulletin 12 (1981), https://www.casact.org/sites/default/files/database/astin_vol12no1_27.pdf. Parent topic: Finite lattice claim severities, compound Poisson aggregate claim coefficients and Panjer recurrence with strictly positive claim sizes. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.casact.org/sites/default/files/database/astin_vol12no1_22.pdf

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Definitions.hex_9e.hex_e0.Def_actuarial_panjerWeightedSeverity

namespace ActuarialValuation

theorem panjerWeightedSeverity_nonneg (f : ℕ → ℝ) (k : ℕ) (h : 0 ≤ f k) : 0 ≤ panjerWeightedSeverity f k := by sorry

end ActuarialValuation
