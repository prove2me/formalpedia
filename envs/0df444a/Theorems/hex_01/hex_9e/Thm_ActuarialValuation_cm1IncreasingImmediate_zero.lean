-- Prove2me | Theorems.hex_01.hex_9e.Thm_ActuarialValuation_cm1IncreasingImmediate_zero
-- name    : ActuarialValuation.cm1IncreasingImmediate_zero
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-09T21:54:19.9179+00:00
-- url     : https://prove2.me/theorems/019e65e1-a6bd-4e9b-a0b1-744292d77234
-- title:
--   Annuity certain identities: cm1IncreasingImmediate_zero
-- statement:
--   Empty increasing annuity value vanishes. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived CM1 mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   (Ia)_0=0
--   $$
-- source:
--   Original derived formalisation, CM1_new_formula.pdf page 4. Institute and Faculty of Actuaries, CM1 2026 syllabus, Sections 1–2, https://actuaries.org.uk/media/yfnkmkbq/cm1_syllabus-2026-_final-proof.pdf; CM1_new_formula.pdf (user study notes), pages 1–4; standard actuarial financial mathematics and Redington local immunisation. Parent topic: CM1 financial mathematics: compound rates, annuity-certain, loan amortisation, bond discounting, duration, convexity and local Redington immunisation. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Definitions.hex_48.hex_59.Def_actuarial_cm1IncreasingImmediate

namespace ActuarialValuation

theorem cm1IncreasingImmediate_zero (i : ℝ) : cm1IncreasingImmediate i 0 = 0 := by sorry

end ActuarialValuation
