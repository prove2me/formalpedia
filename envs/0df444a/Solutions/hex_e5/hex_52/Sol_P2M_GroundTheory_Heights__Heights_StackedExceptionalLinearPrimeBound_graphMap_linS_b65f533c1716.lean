-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_StackedExceptionalLinearPrimeBound_graphMap_linS_b65f533c1716
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:49:47.591421+00:00
-- url     : https://prove2.me/submissions/0c7e6fe2-4d4f-4652-b0be-40c8c270fb56

import Mathlib
import Definitions.hex_e0.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcResidue
import Definitions.hex_70.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualCotangentKer
import Definitions.hex_ea.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcGeoFirst
import Definitions.hex_cc.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcLinPrimeLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.StackedExceptionalLinearPrimeBound
open StackedExceptionalFirstGeometric
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [NumberField K] {i : ℕ} {T : Type} [Fintype T] [DecidableEq T]
namespace GroundTheory.Heights₂.Heights.StackedExceptionalLinearPrimeBound
theorem _root_.solution {F' : HermLattice K i} (b' : Module.Basis T ℤ (dualLattice F')) (a : T → ℤ) (m : T → ℤ) :
    graphMap (dualIdeal b') (linForm (stackedDiag a)) (linS m) =
      C (Ideal.Quotient.mk (dualIdeal b') (linD fun s => m s * a s)) * X () := by
  rw [linS, linD, map_sum, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_mul, graphSecond, graphMap, eval₂Hom_C, eval₂Hom_X']
  simp [linForm, stackedDiag, mul_assoc]
end GroundTheory.Heights₂.Heights.StackedExceptionalLinearPrimeBound
