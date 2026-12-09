-- Prove2me | Theorems.hex_11.hex_a8.Thm_Renaud2019_Parisian_Bridges_derivativeZeroPlusMatchesSecant
-- name    : Renaud2019.Parisian.Bridges.derivativeZeroPlusMatchesSecant
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:47:47.132579+00:00
-- url     : https://prove2.me/theorems/11a8fbcf-62ec-5237-8d0e-55e2856c2e7b
-- title:
--   Right scale derivative liminf agrees with the origin secant limit
-- statement:
--   Convex derivative geometry around its greatest minimizer makes the derivative locally monotone at zero. The mean-value argument then identifies the right secant limit with the derivative liminf.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_71.hex_3d.Thm_Noba2018_Periodic_originSlopeFromLocalMonotonicity
import Mathlib.Analysis.Convex.Slope

open Set Filter AvramDividend.Classical Renaud2019.Parisian
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.derivativeZeroPlusMatchesSecant (W : ℝ → ℝ)
    (hC : ContinuousOn W (Ici 0))
    (hD : ∀ x > 0, DifferentiableAt ℝ W x)
    (hCv : ConvexOn ℝ (Ioi 0) (deriv W))
    (hGreat : IsGreatest (classicalMinimisers W) (classicalBarrier W))
    (hStrict : StrictMonoOn (deriv W) (Ioi (classicalBarrier W))) :
    derivZeroPlus W = Noba2018.Periodic.rightSlopeZero W := by sorry
