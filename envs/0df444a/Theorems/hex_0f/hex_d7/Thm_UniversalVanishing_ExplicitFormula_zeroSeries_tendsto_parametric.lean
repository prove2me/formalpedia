-- Prove2me | Theorems.hex_0f.hex_d7.Thm_UniversalVanishing_ExplicitFormula_zeroSeries_tendsto_parametric
-- name    : UniversalVanishing.ExplicitFormula.zeroSeries_tendsto_parametric
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T17:03:42.459074+00:00
-- url     : https://prove2.me/theorems/0fd7f47a-2020-5311-bacc-77d6ec0ce5c0
-- title:
--   Height-ordered convergence of the negative zero series
-- statement:
--   Height-ordered convergence of the negative zero series.
-- source:
--   Attached universal-vanishing-3.zip, UniversalVanishing.ExplicitConsequences; exact Lean declaration migrated with autoImplicit=false.

import Definitions.hex_61.hex_df.Def_UniversalVanishing_ExplicitFormulaWitness_Defs

open Complex Filter Set ArithmeticFunction
open scoped Topology Nat.Prime Chebyshev
open UniversalVanishing.ExplicitFormula

theorem UniversalVanishing.ExplicitFormula.zeroSeries_tendsto_parametric
    {x : ℝ} (hx : 1 < x) (hE4 : UniversalVanishing.ExplicitFormula.E4Witness) :
    Tendsto (fun N : ℕ => zeroWindowSum x (N : ℝ)) atTop
      (𝓝 ((Classical.choose hE4) x)) := by sorry
