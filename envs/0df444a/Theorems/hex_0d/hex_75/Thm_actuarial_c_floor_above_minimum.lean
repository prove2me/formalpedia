-- Prove2me | Theorems.hex_0d.hex_75.Thm_actuarial_c_floor_above_minimum
-- name    : actuarial_c_floor_above_minimum
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-12T21:22:42.921386+00:00
-- url     : https://prove2.me/theorems/0d756af3-8ff6-40b9-a747-6d1624be125c
-- title:
--   Minimum benefit is a contractual lower bound
-- statement:
--   Minimum benefit is a contractual lower bound.
--
--   Mathematical relation:
--
--   $$
--   \max(f,b_j)\ge f
--   $$
--
--   For this statement, the yearly death event, valuation origin and life-law normalisation follow the stated hypotheses. Death benefits are settled at the end of the policy year, whereas a maturity amount is payable at its anniversary. Every formula represents a currently open formal obligation unless it is a definition.
-- source:
--   Original derived finite life-contingency specification; S. David Promislow (2015), Fundamentals of Actuarial Mathematics, 3rd edition, Chapter 5, Section 5.2, variable death-benefit vector, printed p. 62. https://www.oreilly.com/library/view/fundamentals-of-actuarial/9781118782521/ftoc.xhtml. The cited material establishes actuarial context and payment conventions. This particular finite Lean declaration is not a verbatim published theorem.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_73.hex_e6.Def_actuarial_c_floorBenefit

open ActuarialAssurances

theorem actuarial_c_floor_above_minimum (f : ℝ) (b : ℕ → ℝ) (j : ℕ) : f ≤ floorBenefit f b j := by sorry
