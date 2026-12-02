-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.IC.half_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T10:54:46.615281+00:00
-- url     : https://prove2.me/submissions/f4d34df2-b3ca-4160-922b-043e15a6dce8

import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_06.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExhaustFStatementPfE
import Definitions.hex_e6.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SiegelSpaceAlgebraHolds
import Definitions.hex_c3.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpCStatementPfA
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix ComplexOrder
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
open ReciprocityTheory.ChartRestriction.G.AR.Up.IC
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.IC
theorem _root_.solution {w : ℝ≥0∞} {p ψ : ℝ} (hw : ENNReal.ofReal (Real.exp (-(p + ψ))) ≤ w) :
    (ENNReal.ofReal (Real.exp (-p)) / w) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (Real.exp (ψ / 2)) := by
  have h1 : ENNReal.ofReal (Real.exp (-p)) / w ≤ ENNReal.ofReal (Real.exp ψ) := by
    calc ENNReal.ofReal (Real.exp (-p)) / w
        ≤ ENNReal.ofReal (Real.exp (-p)) / ENNReal.ofReal (Real.exp (-(p + ψ))) :=
          ENNReal.div_le_div_left hw _
      _ = ENNReal.ofReal (Real.exp (-p) / Real.exp (-(p + ψ))) :=
          (ENNReal.ofReal_div_of_pos (Real.exp_pos _)).symm
      _ = ENNReal.ofReal (Real.exp ψ) := by
          rw [← Real.exp_sub, show -p - -(p + ψ) = ψ by ring]
  calc (ENNReal.ofReal (Real.exp (-p)) / w) ^ (1 / 2 : ℝ)
      ≤ (ENNReal.ofReal (Real.exp ψ)) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow h1 (by norm_num)
    _ = ENNReal.ofReal (Real.exp ψ ^ (1 / 2 : ℝ)) :=
        ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by norm_num)
    _ = ENNReal.ofReal (Real.exp (ψ / 2)) := by
        rw [← Real.exp_mul, mul_one_div]
end ReciprocityTheory.ChartRestriction.G.AR.Up.IC
