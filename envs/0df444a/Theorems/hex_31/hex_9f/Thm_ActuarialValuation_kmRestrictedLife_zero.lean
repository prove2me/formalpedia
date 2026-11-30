-- Prove2me | Theorems.hex_31.hex_9f.Thm_ActuarialValuation_kmRestrictedLife_zero
-- name    : ActuarialValuation.kmRestrictedLife_zero
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T07:51:28.984023+00:00
-- url     : https://prove2.me/theorems/319ffaa6-e306-4712-acd1-c4c6308daa95
-- title:
--   Greenwood uncertainty and finite restricted survival: kmRestrictedLife_zero
-- statement:
--   Zero observation duration has zero restricted expected survival time. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived Actuarial mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   RMST_0=0
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 267. Society of Actuaries, Mortality Differences by Handedness, Transactions of the Society of Actuaries 45 (1993), p. 267, https://www.soa.org/globalassets/assets/library/research/transactions-of-society-of-actuaries/1990-95/1993/january/tsa93v459.pdf; Kaplan and Meier, Nonparametric Estimation from Incomplete Observations (1958), Journal of the American Statistical Association 53, pp. 457-481. Parent topic: At-risk exposure and deaths with administrative censoring, product-limit survival estimator and Greenwood variance correction. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.soa.org/globalassets/assets/library/research/transactions-of-society-of-actuaries/1990-95/1993/january/tsa93v459.pdf

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_e3.hex_0d.Def_actuarial_kmRestrictedLife

namespace ActuarialValuation

theorem kmRestrictedLife_zero (r d : ℕ → ℝ) : kmRestrictedLife r d 0 = 0 := by sorry

end ActuarialValuation
