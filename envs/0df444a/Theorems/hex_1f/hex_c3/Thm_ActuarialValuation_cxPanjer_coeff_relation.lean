-- Prove2me | Theorems.hex_1f.hex_c3.Thm_ActuarialValuation_cxPanjer_coeff_relation
-- name    : ActuarialValuation.cxPanjer_coeff_relation
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T14:00:42.116985+00:00
-- url     : https://prove2.me/theorems/1fc3c7cf-c097-4bb7-a6ec-cf1b2c0c74ef
-- title:
--   Panjer adjustment with mass at zero: cxPanjer_coeff_relation
-- statement:
--   For Bernoulli counts the two Panjer coefficients are related by b=-2a. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived Actuarial mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   b=-2a
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 393. S. David Promislow, Fundamentals of Actuarial Mathematics, third edition (2015), Chapter 21, https://www.oreilly.com/library/view/fundamentals-of-actuarial/9781118782521/ftoc.xhtml; H. H. Panjer, Recursive Evaluation of a Family of Compound Distributions (1981), https://doi.org/10.1017/S0515036100006796. Parent topic: Compound aggregate risk: convolution and probability generating functions, zero claim severity mass, first two moments and (a,b,0) Panjer recurrence. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.oreilly.com/library/view/fundamentals-of-actuarial/9781118782521/ftoc.xhtml

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_f4.hex_75.Def_actuarial_cxPanjerA
import Definitions.hex_5d.hex_97.Def_actuarial_cxPanjerB

namespace ActuarialValuation

theorem cxPanjer_coeff_relation (p0 p1 : ℝ) : cxPanjerB p0 p1 = -2*cxPanjerA p0 p1 := by sorry

end ActuarialValuation
