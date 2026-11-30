-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_StackedGraphHorizontal_multAt_eq_of_mul_mem_fe78fe3677c7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:09:17.884893+00:00
-- url     : https://prove2.me/submissions/a96113f7-30b9-4328-8e52-f9dab65fb981

import Mathlib
import Definitions.hex_fe.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedGraph
import Definitions.hex_dd.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualTopSimpleStacked
import Definitions.hex_85.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedGraphHorizontal
import Theorems.hex_67.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_StackedGraphHorizontal_length_localized_eq_6dea02417ee9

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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.StackedGraphHorizontal
namespace GroundTheory.Heights₂.Heights.StackedGraphHorizontal
theorem _root_.solution {K' : Type} [Fintype K'] {ι : K' → Type} [∀ k, Fintype (ι k)]
    {I J W : Ideal (MRing ι)} (hIJ : I ≤ J) {s : MRing ι} (hs : s ∉ W) (hsJ : ∀ x ∈ J, s * x ∈ I) :
    multAt I W = multAt J W := by
  by_cases hW : W.IsPrime
  · rw [multAt, multAt, dif_pos hW, dif_pos hW]
    exact congrArg ENat.toNat (length_localized_eq hIJ hs hsJ)
  · rw [multAt, multAt, dif_neg hW, dif_neg hW]
end GroundTheory.Heights₂.Heights.StackedGraphHorizontal
