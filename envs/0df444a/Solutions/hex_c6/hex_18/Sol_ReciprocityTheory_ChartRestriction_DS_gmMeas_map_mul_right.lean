-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.gmMeas_map_mul_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:58:49.559781+00:00
-- url     : https://prove2.me/submissions/40b37ed0-e02f-4264-8083-bfb305587c04

import Definitions.hex_fa.hex_b3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_TriDens
import Definitions.hex_35.hex_11.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_LeftMulMapEqTransposeConj
import Theorems.hex_74.hex_42.Thm_ReciprocityTheory_ChartRestriction_DS_gl_density_right_mul
import Theorems.hex_81.hex_68.Thm_ReciprocityTheory_ChartRestriction_DS_map_gaussian_measure_eq
import Theorems.hex_77.hex_76.Thm_ReciprocityTheory_ChartRestriction_DS_ofReal_norm_det_zpow_ne_zero
import Theorems.hex_50.hex_4e.Thm_ReciprocityTheory_ChartRestriction_DS_map_volume_mul_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {N : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (g : Matrix (Fin N) (Fin N) ℂ) (hg : g.det ≠ 0) :
    Measure.map (fun Z : Fin N → Fin N → ℂ => Matrix.of.symm (Matrix.of Z * g)) (gmMeas N) = gmMeas N := by
  have hmeas : Measurable (fun Z : Fin N → Fin N → ℂ => Matrix.of.symm (Matrix.of Z * g)) :=
    (rightMulLinear g).continuous_of_finiteDimensional.measurable
  exact map_gaussian_measure_eq hmeas (ofReal_norm_det_zpow_ne_zero g hg) ENNReal.ofReal_ne_top (map_volume_mul_right g hg)
    (gl_density_right_mul g)
end ReciprocityTheory.ChartRestriction.DS
