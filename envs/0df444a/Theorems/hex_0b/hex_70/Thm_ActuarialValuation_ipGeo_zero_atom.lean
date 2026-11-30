-- Prove2me | Theorems.hex_0b.hex_70.Thm_ActuarialValuation_ipGeo_zero_atom
-- name    : ActuarialValuation.ipGeo_zero_atom
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T18:10:51.292465+00:00
-- url     : https://prove2.me/theorems/0b70ab9e-fb97-4b90-8e4a-ed5732f33b95
-- title:
--   Probability generating functions, mass normalisation and zero atoms: ipGeo_zero_atom
-- statement:
--   Geometric compound zero atom includes denominator correction. This original derived actuarial relation uses the parameter restrictions, endpoints and units stated in the separate formal theorem or definition.
--
--   Mathematical relation:
--
--   $$
--   g_k=\sum_{n=0}^{\infty}p_n(f^{*n})_k,\quad g_0=G_N(f_0)
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 22. Harry H. Panjer (1981), Recursive Evaluation of a Family of Compound Distributions, https://doi.org/10.1017/S0515036100006796; Sundt and Jewell (1981), Further Results, https://doi.org/10.1017/S0515036100006802; Promislow (2015), Fundamentals of Actuarial Mathematics, chapter 21. Parent topic: Poisson and geometric count laws, infinite frequency-severity convolution, analytic probability generating functions and corrected aggregate recursions. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.casact.org/abstract/recursive-evaluation-family-compound-distributions

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Definitions.hex_d0.hex_80.Def_actuarial_ipGeo
import Definitions.hex_75.hex_d2.Def_actuarial_ipCompound

namespace ActuarialValuation

theorem ipGeo_zero_atom (q : ℝ) (f : ℕ → ℝ) (hq0 : 0≤q) (hq1 : q<1) (hf0 : 0≤f 0) (hf1 : f 0≤1) : ipCompound (ipGeo q) f 0=(1-q)/(1-q*f 0) := by sorry

end ActuarialValuation
