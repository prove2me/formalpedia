-- Prove2me | Theorems.hex_29.hex_ac.Thm_actuarial_c_survival_monotone
-- name    : actuarial_c_survival_monotone
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-12T21:00:28.802411+00:00
-- url     : https://prove2.me/theorems/29ac5e64-7437-4b14-a124-c66ec87cbebc
-- title:
--   Later survival probability cannot exceed earlier
-- statement:
--   Later survival probability cannot exceed earlier.
--
--   Mathematical relation:
--
--   $$
--   S(j)\le S(i),\quad i\le j
--   $$
--
--   For this statement, the yearly death event, valuation origin and life-law normalisation follow the stated hypotheses. Death benefits are settled at the end of the policy year, whereas a maturity amount is payable at its anniversary. Every formula represents a currently open formal obligation unless it is a definition.
-- source:
--   Original derived finite life-contingency specification; S. David Promislow (2015), Fundamentals of Actuarial Mathematics, 3rd edition, Chapter 5, Sections 5.1–5.2, occurrence and death-year timing, printed p. 61. https://www.oreilly.com/library/view/fundamentals-of-actuarial/9781118782521/ftoc.xhtml. The cited material establishes actuarial context and payment conventions. This particular finite Lean declaration is not a verbatim published theorem.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_cf.hex_73.Def_actuarial_c_alive
import Definitions.hex_ac.hex_c4.Def_actuarial_c_surv

open ActuarialAssurances

theorem actuarial_c_survival_monotone (h i j : ℕ) (p : ℕ → ℝ) (hp : ∀ k, 0 ≤ p k) (hij : i ≤ j) : surv h p j ≤ surv h p i := by sorry
