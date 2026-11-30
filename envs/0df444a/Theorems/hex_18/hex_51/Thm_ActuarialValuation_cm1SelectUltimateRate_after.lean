-- Prove2me | Theorems.hex_18.hex_51.Thm_ActuarialValuation_cm1SelectUltimateRate_after
-- name    : ActuarialValuation.cm1SelectUltimateRate_after
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-09T21:59:41.756973+00:00
-- url     : https://prove2.me/theorems/1851443f-6aec-4f36-bc3a-48e6689f11f7
-- title:
--   Select, UDD and constant force: cm1SelectUltimateRate_after
-- statement:
--   At the select period boundary and beyond, only ultimate rates apply. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived CM1 mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   t\ge k\Longrightarrow q_{[x]+t}=q^U_{x+t}
--   $$
-- source:
--   Original derived formalisation, CM1_new_formula.pdf page 6. Institute and Faculty of Actuaries, CM1 2026 syllabus, Section 3, https://actuaries.org.uk/media/yfnkmkbq/cm1_syllabus-2026-_final-proof.pdf; Dickson, Hardy and Waters, Actuarial Mathematics for Life Contingent Risks (2009), chapters 3 and 8, https://www.cambridge.org/core/books/actuarial-mathematics-for-life-contingent-risks/51C0B04099D4DE1D1DDEF9551024133B/listing; CM1_new_formula.pdf (user study notes), pages 5–8. Parent topic: CM1 survival probabilities, life tables, UDD/constant force, select mortality, joint and last survivor benefits, reversionary annuities. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Definitions.hex_52.hex_d2.Def_actuarial_cm1SelectUltimateRate

namespace ActuarialValuation

theorem cm1SelectUltimateRate_after (select : ℕ → ℕ → ℝ) (ultimate : ℕ → ℝ) (x k t : ℕ) (h : k ≤ t) : cm1SelectUltimateRate select ultimate x k t = ultimate (x+t) := by sorry

end ActuarialValuation
