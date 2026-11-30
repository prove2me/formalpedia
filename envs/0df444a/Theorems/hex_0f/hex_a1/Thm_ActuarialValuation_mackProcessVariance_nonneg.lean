-- Prove2me | Theorems.hex_0f.hex_a1.Thm_ActuarialValuation_mackProcessVariance_nonneg
-- name    : ActuarialValuation.mackProcessVariance_nonneg
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T11:30:41.32299+00:00
-- url     : https://prove2.me/theorems/0fa19be8-5018-47f0-8d71-ba11b128c205
-- title:
--   Process error, estimation error and reserve variance: mackProcessVariance_nonneg
-- statement:
--   Mack process variability is nonnegative under nonnegative variance and claim volume. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived Actuarial mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   s,c\ge0\Rightarrow v_p\ge0
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 213. Thomas Mack (1993), Distribution-free Calculation of the Standard Error of Chain Ladder Reserve Estimates, ASTIN Bulletin 23(2), pp. 213-225, https://www.casact.org/sites/default/files/database/astin_vol23no2_213.pdf; Thomas Mack (1999), The Standard Error of Chain Ladder Reserve Estimates: Recursive Calculation and Inclusion of a Tail Factor, https://www.casact.org/sites/default/files/database/astin_vol29no2_361.pdf. Parent topic: Mack claims reserving uncertainty, finite conditional development factor moments, process variance and estimation uncertainty. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.casact.org/sites/default/files/database/astin_vol23no2_213.pdf

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_ea.hex_cb.Def_actuarial_mackProcessVariance

namespace ActuarialValuation

theorem mackProcessVariance_nonneg (s c : ℝ) (hs : 0 ≤ s) (hc : 0 ≤ c) : 0 ≤ mackProcessVariance s c := by sorry

end ActuarialValuation
