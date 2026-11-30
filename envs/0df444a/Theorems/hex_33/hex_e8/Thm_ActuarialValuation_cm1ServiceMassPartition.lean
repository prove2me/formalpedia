-- Prove2me | Theorems.hex_33.hex_e8.Thm_ActuarialValuation_cm1ServiceMassPartition
-- name    : ActuarialValuation.cm1ServiceMassPartition
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-09T22:54:11.118373+00:00
-- url     : https://prove2.me/theorems/33e8022c-3ac3-4379-9c06-3bab321a27b8
-- title:
--   Cause probabilities and transitions: cm1ServiceMassPartition
-- statement:
--   The full pension cohort partitions into all competing causes of exit and eventual continued active service. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived CM1 mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   P(\mathrm{active\ at\ }N)+P(\mathrm{exit\ before\ }N)=1
--   $$
-- source:
--   Original derived result. Dickson, Hardy and Waters (2009), Multiple State Models, Chapter 8, printed page 256, multiple decrement models; Chapter 9, page 297, pension service tables. Dickson, Hardy and Waters, Actuarial Mathematics for Life Contingent Risks (2009), Chapters 8-9, multiple decrement models and pension service tables, https://www.cambridge.org/core/books/abs/actuarial-mathematics-for-life-contingent-risks/multiple-state-models/BFEB2CD04A3EA012FCB1C7E3A326E9A0; IFoA CM1 2026 syllabus, https://actuaries.org.uk/media/yfnkmkbq/cm1_syllabus-2026-_final-proof.pdf. Parent topic: Pension service tables, retirement withdrawal and death as competing decrement causes, conservation of cohort mass and actuarial benefit PV. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_93.hex_cf.Def_actuarial_cm1ServiceValid
import Definitions.hex_b3.hex_a7.Def_actuarial_cm1ServiceTotalExits
import Definitions.hex_10.hex_27.Def_actuarial_cm1ServiceTerminalMass

namespace ActuarialValuation

theorem cm1ServiceMassPartition (l : ℕ → ℝ) (d : ℕ → ℕ → ℝ) (N m : ℕ) (h : cm1ServiceValid l d N m) (h0 : l 0 ≠ 0) : cm1ServiceTerminalMass l N + cm1ServiceTotalExits d N m / l 0 = 1 := by sorry

end ActuarialValuation
