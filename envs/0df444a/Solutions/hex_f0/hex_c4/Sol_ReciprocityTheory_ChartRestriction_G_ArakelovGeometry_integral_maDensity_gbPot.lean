-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.integral_maDensity_gbPot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T14:34:02.163291+00:00
-- url     : https://prove2.me/submissions/19e905f7-7bd8-48b0-a5a7-185f6c8cac63

import Definitions.hex_9f.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_IsSemipositiveOn
import Definitions.hex_9b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterFS
import Definitions.hex_d4.hex_f3.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_MdiscSt
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Definitions.hex_da.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_AMassStA
import Theorems.hex_bd.hex_4f.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_gaM_integral_fsDens
import Theorems.hex_0c.hex_21.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_maDensity_gbPot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open MeasureTheory Set Filter Topology
open scoped ENNReal
open ReciprocityTheory.ChartRestriction.G.Geo
variable {D : ℕ}
namespace ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
theorem _root_.solution (D : ℕ) : ∫ y : Fin D → ℂ, maDensity (fun _ : Fin D => gbPot) y = 1 := by
  simp_rw [maDensity_gbPot]
  rw [integral_const_mul, gaM_integral_fsDens]
  have : (D.factorial : ℝ) ≠ 0 := by positivity
  have : Real.pi ^ D ≠ 0 := pow_ne_zero _ Real.pi_ne_zero
  field_simp
end ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
