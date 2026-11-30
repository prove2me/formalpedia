-- Prove2me | Theorems.hex_45.hex_ac.Thm_ActuarialValuation_svMakeham_start
-- name    : ActuarialValuation.svMakeham_start
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T10:25:15.835708+00:00
-- url     : https://prove2.me/theorems/45ac06e5-45e3-47b0-ba97-256b8ea2d609
-- title:
--   Exponential Gompertz Makeham hazards and insurance valuation: svMakeham_start
-- statement:
--   Makeham cumulative hazard is zero at its origin.
--
--   Mathematical relation:
--
--   $$
--   svMakeham\_start
--   $$
--   Original derived theorem target; the Lean statement gives the exact conditions and result.
-- source:
--   Original derived actuarial mathematics inspired by Promislow (2015), chapters 14, 8 and Appendix A, published book reference https://www.oreilly.com/library/view/fundamentals-of-actuarial/9781118782521/; supporting published actuarial reference https://www.actuaries.org.uk/system/files/field/document/Technical%20Workshop%20October%202019%20Slide%20Deck.pdf. Published source page 211 of Promislow's 2015 edition provides the thematic mathematical context. The target Lean identity is an original derivation, not a verbatim published result.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_e9.hex_8b.Def_actuarial_svMakehamCumulativeHazard

namespace ActuarialValuation

theorem svMakeham_start (a b c : ℝ) : svMakehamCumulativeHazard a b c 0 = 0 := by sorry

end ActuarialValuation
