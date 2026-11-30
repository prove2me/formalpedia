-- Prove2me | Theorems.hex_3c.hex_05.Thm_ActuarialValuation_ipFold_successor
-- name    : ActuarialValuation.ipFold_successor
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T18:03:37.601544+00:00
-- url     : https://prove2.me/theorems/3c05a538-efa3-4ead-a39e-212545c2d68d
-- title:
--   Countably infinite count laws and convolution powers: ipFold_successor
-- statement:
--   Adding a claim adds a true convolution. This original derived actuarial relation uses the parameter restrictions, endpoints and units stated in the separate formal theorem or definition.
--
--   Mathematical relation:
--
--   $$
--   p_n^{\mathrm{Poi}}=e^{-\lambda}\frac{\lambda^n}{n!}
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 22. Harry H. Panjer (1981), Recursive Evaluation of a Family of Compound Distributions, https://doi.org/10.1017/S0515036100006796; Sundt and Jewell (1981), Further Results, https://doi.org/10.1017/S0515036100006802; Promislow (2015), Fundamentals of Actuarial Mathematics, chapter 21. Parent topic: Poisson and geometric count laws, infinite frequency-severity convolution, analytic probability generating functions and corrected aggregate recursions. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.casact.org/abstract/recursive-evaluation-family-compound-distributions

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Definitions.hex_35.hex_8b.Def_actuarial_ipConvolve
import Definitions.hex_95.hex_df.Def_actuarial_ipFold

namespace ActuarialValuation

theorem ipFold_successor (f : ℕ → ℝ) (n k : ℕ) : ipFold f (n+1) k=ipConvolve f (ipFold f n) k := by sorry

end ActuarialValuation
