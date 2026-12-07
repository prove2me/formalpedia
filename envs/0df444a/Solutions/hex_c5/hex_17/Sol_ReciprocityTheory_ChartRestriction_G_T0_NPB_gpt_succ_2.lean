-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.G.T0.NPB.gpt_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:07:55.060643+00:00
-- url     : https://prove2.me/submissions/9216eb65-35bc-4fe9-be78-8bd59c28d90e

import Definitions.hex_85.hex_81.Def_ReciprocityTheory_SemistableReduction_AeBlockSphereEvalNeZero
import Definitions.hex_44.hex_f0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_CastAddNeNatAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.T0 ReciprocityTheory.ChartRestriction.G.T0.NPB
open MvPolynomial MeasureTheory ReciprocityTheory.MultiplicativeHeights
variable {K : Type} [Field K] {D N : ℕ}
theorem solution (tt : Fin D × Fin (N + 1) → ℂ) (y : Fin (N + 1 + D) → ℂ) (i : Fin D)
    (j : Fin (N + 1)) : gpt tt y (i.succ, j) = y (Fin.natAdd (N + 1) i) * tt (i, j) := by 
  rfl
