-- Prove2me | Theorems.hex_36.hex_3d.Thm_ActuarialValuation_cm1ReversionaryValue_fundamental
-- name    : ActuarialValuation.cm1ReversionaryValue_fundamental
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-09T22:43:37.57554+00:00
-- url     : https://prove2.me/theorems/363dadc5-90d3-4535-ac7f-060a446f4c8a
-- title:
--   Joint, last-survivor and reversionary benefits: cm1ReversionaryValue_fundamental
-- statement:
--   The genuine contingent annuity capstone combines positivity, reversionary partition and inclusion-exclusion for any valid dependent joint survival model, not just independent lives. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived CM1 mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   a_{x|y}\ge0,\ a_{x|y}+a_{xy}=a_y,\ a_{\rm last}+a_{xy}=a_x+a_y
--   $$
-- source:
--   Original derived formalisation, CM1_new_formula.pdf page 7. Institute and Faculty of Actuaries, CM1 2026 syllabus, Section 3, https://actuaries.org.uk/media/yfnkmkbq/cm1_syllabus-2026-_final-proof.pdf; Dickson, Hardy and Waters, Actuarial Mathematics for Life Contingent Risks (2009), chapters 3 and 8, https://www.cambridge.org/core/books/actuarial-mathematics-for-life-contingent-risks/51C0B04099D4DE1D1DDEF9551024133B/listing; CM1_new_formula.pdf (user study notes), pages 5–8. Parent topic: CM1 survival probabilities, life tables, UDD/constant force, select mortality, joint and last survivor benefits, reversionary annuities. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Definitions.hex_50.hex_f4.Def_actuarial_cm1SingleLifeAnnuity
import Definitions.hex_d8.hex_bb.Def_actuarial_cm1JointLifeAnnuity
import Definitions.hex_e9.hex_63.Def_actuarial_cm1ReversionaryAnnuity
import Definitions.hex_bf.hex_08.Def_actuarial_cm1LastSurvivorAnnuity

namespace ActuarialValuation

theorem cm1ReversionaryValue_fundamental (discount pX pY both : ℕ → ℝ) (n : ℕ) (hd : ∀ t ∈ Finset.range n, 0 ≤ discount t) (hjoint : ∀ t ∈ Finset.range n, 0 ≤ both t ∧ both t ≤ pX t ∧ both t ≤ pY t) :
  (0 ≤ cm1ReversionaryAnnuity discount pY both n) ∧
  (cm1ReversionaryAnnuity discount pY both n + cm1JointLifeAnnuity discount both n = cm1SingleLifeAnnuity discount pY n) ∧
  (cm1LastSurvivorAnnuity discount pX pY both n + cm1JointLifeAnnuity discount both n = cm1SingleLifeAnnuity discount pX n + cm1SingleLifeAnnuity discount pY n) := by sorry

end ActuarialValuation
