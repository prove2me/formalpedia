-- Prove2me | Theorems.hex_37.hex_ec.Thm_ActuarialValuation_xlZeroLoading
-- name    : ActuarialValuation.xlZeroLoading
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-09T09:08:10.592978+00:00
-- url     : https://prove2.me/theorems/37ec37de-bf5d-46f8-828f-2fc323dde072
-- title:
--   Zero loading leaves expected total cost independent of retention
-- statement:
--   With a premium equal to expected ceded claims, total expected insurer cost is gross expected claim regardless of retention.
--
--   **Mathematical statement**
--
--   $$
--   C_0(a)=\mathbb E[Z]
--   $$
-- source:
--   Bäuerle and Glauner (2021), Minimizing spectral risk measures applied to Markov decision processes, Section 6 Dynamic optimal reinsurance, https://doi.org/10.1007/s00186-021-00746-w, expected premium principle pi_R(X)=(1+theta)E[X]; Glauner (2022), Dynamic reinsurance in discrete time minimizing the insurer's cost of capital, Scandinavian Actuarial Journal https://doi.org/10.1080/03461238.2021.1964590; Brachetta Ceci (2019), Optimal Excess-of-Loss Reinsurance for Stochastic Factor Risk Models, https://doi.org/10.3390/risks7020048

import Mathlib
import Definitions.hex_d4.hex_cf.Def_actuarial_xlExpectedLoss
import Definitions.hex_02.hex_28.Def_actuarial_xlExpectedValuePremiumCost
open MeasureTheory

namespace ActuarialValuation

theorem xlZeroLoading {Ω : Type*} [Fintype Ω] (w z : Ω → ℝ) (a : ℝ)
  :
  xlExpectedValuePremiumCost w z a 0 = xlExpectedLoss w z := by sorry

end ActuarialValuation
