-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.G.I2.Col.Hf_eq_inner
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:17:08.196483+00:00
-- url     : https://prove2.me/submissions/c3667e0e-dddb-47e0-a3fc-11144883c0fc

import Definitions.hex_e6.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SplitA
import Definitions.hex_0b.hex_41.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SecondProjectionOrthogonalComplement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open Complex
open scoped InnerProductSpace
noncomputable section
open ReciprocityTheory.ChartRestriction.G.I2.Col
variable {ι : Type} [Fintype ι]
variable (K : Submodule ℝ (EuclideanSpace ℂ ι))
theorem solution (v w : EuclideanSpace ℂ ι) : Hf v w = ⟪w, v⟫_ℂ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
