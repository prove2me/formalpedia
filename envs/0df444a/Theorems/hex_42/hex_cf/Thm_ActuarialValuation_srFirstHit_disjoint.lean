-- Prove2me | Theorems.hex_42.hex_cf.Thm_ActuarialValuation_srFirstHit_disjoint
-- name    : ActuarialValuation.srFirstHit_disjoint
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T18:08:37.059382+00:00
-- url     : https://prove2.me/theorems/42cfc8a8-0a8a-44ab-92d3-d84c09c9df90
-- title:
--   Embedded Poisson-arrival capital paths and first-passage partition: srFirstHit_disjoint
-- statement:
--   Distinct first-ruin times cannot both occur on the same path. This original derived actuarial relation uses the parameter restrictions, endpoints and units stated in the separate formal theorem or definition.
--
--   Mathematical relation:
--
--   $$
--   U_n=u+c\sum_{j<n}W_j-\sum_{j<n}Y_j
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 3. S. David Promislow (2015), Fundamentals of Actuarial Mathematics, chapter 23, https://www.oreilly.com/library/view/fundamentals-of-actuarial/9781118782521/ftoc.xhtml; Hanspeter Schmidli, Risk Theory (2017), https://link.springer.com/book/10.1007/978-3-319-72005-0; probability ruin bound overview https://www.mdpi.com/2227-9091/12/2/28. Parent topic: Actual compound-Poisson embedded arrival paths, measurable first ruin events, disjoint first-hit times, deficit and conditional stopped-exponential Lundberg bound. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.mdpi.com/2227-9091/12/2/28

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Definitions.hex_bb.hex_a1.Def_actuarial_srFirstHit

namespace ActuarialValuation

theorem srFirstHit_disjoint {Ω : Type*} (u c : ℝ) (W Y : ℕ → Ω → ℝ) (n m : ℕ) (h : n≠m) (ω : Ω) : ¬(srFirstHit u c W Y n ω ∧ srFirstHit u c W Y m ω) := by sorry

end ActuarialValuation
