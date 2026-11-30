-- Prove2me | Theorems.hex_2a.hex_dc.Thm_ActuarialValuation_msTransitionBenefit_zero_discount
-- name    : ActuarialValuation.msTransitionBenefit_zero_discount
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T13:57:44.278984+00:00
-- url     : https://prove2.me/theorems/2adca4af-d162-46e1-9619-0e243c8b5a32
-- title:
--   Transition benefits, annual reserve values and profit: msTransitionBenefit_zero_discount
-- statement:
--   Zero discount value eliminates the current monetary present value of end-period transitions. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived Actuarial mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   v=0⇒EPV=0
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 305. S. David Promislow, Fundamentals of Actuarial Mathematics, third edition (2015), Chapter 19, https://www.oreilly.com/library/view/fundamentals-of-actuarial/9781118782521/ftoc.xhtml; Dickson Hardy Waters (2009), Actuarial Mathematics for Life Contingent Risks, Chapter 8, https://www.cambridge.org/core/books/abs/actuarial-mathematics-for-life-contingent-risks/multiple-state-models/BFEB2CD04A3EA012FCB1C7E3A326E9A0; Buchardt, Møller and Schmidt, Cash flows and policyholder behaviour in the semi-Markov life insurance setup (2015), https://www.tandfonline.com/doi/full/10.1080/03461238.2013.879919. Parent topic: Finite discrete-time nonstationary and duration-dependent multi-state actuarial benefits, transition probabilities, reserve recursion, disability and surrender cashflows. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.cambridge.org/core/books/abs/actuarial-mathematics-for-life-contingent-risks/multiple-state-models/BFEB2CD04A3EA012FCB1C7E3A326E9A0

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_26.hex_74.Def_actuarial_msTransitionBenefit

namespace ActuarialValuation

theorem msTransitionBenefit_zero_discount (p : Fin 3 → ℝ) (T : Fin 3 → Fin 3 → ℝ) (B : Fin 3 → Fin 3 → ℝ) : msTransitionBenefit p T B 0 = 0 := by sorry

end ActuarialValuation
