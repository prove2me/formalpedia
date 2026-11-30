-- Prove2me | Theorems.hex_18.hex_c7.Thm_ActuarialValuation_cxRelativeRisk_add
-- name    : ActuarialValuation.cxRelativeRisk_add
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T18:03:57.862428+00:00
-- url     : https://prove2.me/theorems/18c782a3-01ba-43d2-bdc2-c6ae0aee173b
-- title:
--   Positive proportional hazards and cumulative survival: cxRelativeRisk_add
-- statement:
--   Hazard multipliers combine multiplicatively across covariate shifts. This original derived actuarial relation uses the parameter restrictions, endpoints and units stated in the separate formal theorem or definition.
--
--   Mathematical relation:
--
--   $$
--   \lambda(t\mid z)=\lambda_0(t)e^{\beta z},\quad S(t\mid z)=e^{-\Lambda_0(t)e^{\beta z}}
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 190. D. R. Cox (1972), Regression Models and Life-Tables, Journal of the Royal Statistical Society B 34:187–202, https://doi.org/10.1111/j.2517-6161.1972.tb00899.x; S. David Promislow (2015), Fundamentals of Actuarial Mathematics, lifetime failure-time models. Parent topic: Multiplicative baseline hazard, finite at-risk sets, partial likelihood, censored selection, score derivatives and survival prediction. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://doi.org/10.1111/j.2517-6161.1972.tb00899.x

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Definitions.hex_3f.hex_dd.Def_actuarial_cxRelativeRisk

namespace ActuarialValuation

theorem cxRelativeRisk_add (beta z1 z2 : ℝ) : cxRelativeRisk beta (z1+z2)=cxRelativeRisk beta z1*cxRelativeRisk beta z2 := by sorry

end ActuarialValuation
