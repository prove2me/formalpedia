-- Prove2me | Theorems.hex_0c.hex_93.Thm_actuarial_f_tranche_floor_dominates_first
-- name    : actuarial_f_tranche_floor_dominates_first
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-26T20:15:28.466025+00:00
-- url     : https://prove2.me/theorems/0c93d599-8712-47d0-81c8-d991f07e804d
-- title:
--   Tranche floor dominates first
-- statement:
--   Adding per-tranche minima across the pension protects the sum of the first alternatives.
--
--   The defining or asserted relationship is:
--
--   $$
--   \sum_{k}\max(A_k,B_k)\ge\sum_kA_k
--   $$
-- source:
--   Original derived finite-scenario pension contract mathematics. Independent context: Dickson, Hardy and Waters (2020), Chapter 17 (embedded option valuation), https://doi.org/10.1017/9781108784184; Promislow (2015), §13.3.1 (DB pensions), §§4.4 and 15.3 (guaranteed and stochastic annuities), https://www.wiley.com/en-us/Fundamentals+of+Actuarial+Mathematics%2C+3rd+Edition-p-9781118782460. The benefit switches, thresholds, annual maxima and survivor endpoints are explicit illustrative contract terms, not claimed textbook quotations or universally prescribed UK rights. The cited Promislow Chapter 20, financial option contracts begins at p. 337; this is contextual source attribution rather than a claim that the custom pension rule occurs verbatim on that page.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_8f.hex_0e.Def_actuarial_f_trancheFloorTotal

open ActuarialUnderpinsF

theorem actuarial_f_tranche_floor_dominates_first (a b : ℕ → ℝ) (k : ℕ) :
    (∑ i ∈ Finset.range k, a i) ≤ trancheFloorTotal a b k := by sorry
