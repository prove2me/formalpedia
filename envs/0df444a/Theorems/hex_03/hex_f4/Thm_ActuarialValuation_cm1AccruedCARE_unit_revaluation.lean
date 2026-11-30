-- Prove2me | Theorems.hex_03.hex_f4.Thm_ActuarialValuation_cm1AccruedCARE_unit_revaluation
-- name    : ActuarialValuation.cm1AccruedCARE_unit_revaluation
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-09T22:51:40.010266+00:00
-- url     : https://prove2.me/theorems/03f463ce-1b93-4d7a-a298-13d904c2853c
-- title:
--   Pension accrual and valuation: cm1AccruedCARE_unit_revaluation
-- statement:
--   Without revaluation, the CARE pension equals accrual rate times aggregate career salary. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived CM1 mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   R_t=1\Rightarrow B_{\rm CARE}=\alpha\sum S_t
--   $$
-- source:
--   Original derived result. Dickson, Hardy and Waters (2009), Pension Mathematics, Chapter 9, printed page 291, salary scale and benefit accrual. Dickson, Hardy and Waters, Actuarial Mathematics for Life Contingent Risks (2009), Chapter 9, salary scale and pension mathematics, https://doi.org/10.1017/CBO9780511800146; pension accrual formula and CARE benefits, https://api.pageplace.de/preview/DT0400.9781108787406_A49239377/preview-9781108787406_A49239377.pdf; IFoA CM1 2026 syllabus, https://actuaries.org.uk/media/yfnkmkbq/cm1_syllabus-2026-_final-proof.pdf. Parent topic: CM1 pension funding, salary scale projected unit credit, final salary, CARE and terminal value of defined contributions. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_e2.hex_a6.Def_actuarial_cm1CareerSalarySum
import Definitions.hex_35.hex_c8.Def_actuarial_cm1AccruedCARE

namespace ActuarialValuation

theorem cm1AccruedCARE_unit_revaluation (salary : ℕ → ℝ) (n : ℕ) (a : ℝ) : cm1AccruedCARE salary (fun _ => 1) n a = a * cm1CareerSalarySum salary n := by sorry

end ActuarialValuation
