-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.G.I2.cab_finrank
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:21:51.584581+00:00
-- url     : https://prove2.me/submissions/6152fdf6-f592-4500-8ff7-729c61cc5ab2

import Definitions.hex_b7.hex_e9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PropAA
import Definitions.hex_37.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GaussianTailBound
import Definitions.hex_6f.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColAbelB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open MeasureTheory Complex
noncomputable section
variable {ι : Type} [Fintype ι]
theorem solution : Module.finrank ℝ (EuclideanSpace ℂ ι) = 2 * Fintype.card ι := by 
  rw [← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ ι), Complex.finrank_real_complex, finrank_euclideanSpace]
