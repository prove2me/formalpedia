-- Prove2me | Theorems.hex_1f.hex_51.Thm_ActuarialValuation_cm1AnnuityDue_succ
-- name    : ActuarialValuation.cm1AnnuityDue_succ
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-09T21:51:49.267486+00:00
-- url     : https://prove2.me/theorems/1f51f177-3e23-4581-a715-6a1a66932542
-- title:
--   Annuity certain identities: cm1AnnuityDue_succ
-- statement:
--   Appending one in-advance payment increases the annuity by the discount at its payment date. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived CM1 mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   \ddot a_{n+1}=\ddot a_n+v^n
--   $$
-- source:
--   Original derived formalisation, CM1_new_formula.pdf page 3. Institute and Faculty of Actuaries, CM1 2026 syllabus, Sections 1–2, https://actuaries.org.uk/media/yfnkmkbq/cm1_syllabus-2026-_final-proof.pdf; CM1_new_formula.pdf (user study notes), pages 1–4; standard actuarial financial mathematics and Redington local immunisation. Parent topic: CM1 financial mathematics: compound rates, annuity-certain, loan amortisation, bond discounting, duration, convexity and local Redington immunisation. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Definitions.hex_48.hex_4c.Def_actuarial_cm1Discount
import Definitions.hex_8f.hex_8d.Def_actuarial_cm1AnnuityDue

namespace ActuarialValuation

theorem cm1AnnuityDue_succ (i : ℝ) (n : ℕ) : cm1AnnuityDue i (n+1) = cm1AnnuityDue i n + cm1Discount i n := by sorry

end ActuarialValuation
