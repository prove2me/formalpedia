-- Prove2me | Theorems.hex_2c.hex_2f.Thm_ActuarialValuation_nhReserve_deriv
-- name    : ActuarialValuation.nhReserve_deriv
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T18:23:04.809138+00:00
-- url     : https://prove2.me/theorems/2c2fa39a-9297-4f1b-bfcd-476040d27a18
-- title:
--   Cause-contingent insurance and integral Thiele reserves: nhReserve_deriv
-- statement:
--   The multi-state competing-exit prospective reserve satisfies Thiele's equation. This original derived actuarial relation uses the parameter restrictions, endpoints and units stated in the separate formal theorem or definition.
--
--   Mathematical relation:
--
--   $$
--   V'(t)=(\delta+\lambda(t))V(t)-\lambda(t)\bigl(pB_1+(1-p)B_2\bigr)
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 30. S. David Promislow (2015), Fundamentals of Actuarial Mathematics, chapter 19, https://www.oreilly.com/library/view/fundamentals-of-actuarial/9781118782521/ftoc.xhtml; Frederik Møller and colleagues, Multi-state modeling in the mathematics of life insurance, https://www.math.ku.dk/bibliotek/arkivet/phd-theses/phd20cf.pdf; Buchardt, Møller and Schmidt (2015), https://doi.org/10.1080/03461238.2013.879919. Parent topic: Nonstationary linear hazard, competing exits, absorbing three-state transition laws and differentiable integral prospective reserves. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.math.ku.dk/bibliotek/arkivet/phd-theses/phd20cf.pdf

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Definitions.hex_62.hex_57.Def_actuarial_nhReserve
import Definitions.hex_74.hex_fb.Def_actuarial_nhThieleRHS

namespace ActuarialValuation

theorem nhReserve_deriv (a b p δ B1 B2 M T t : ℝ) : HasDerivAt (nhReserve a b p δ B1 B2 M T) (nhThieleRHS a b p δ B1 B2 t (nhReserve a b p δ B1 B2 M T t)) t := by sorry

end ActuarialValuation
