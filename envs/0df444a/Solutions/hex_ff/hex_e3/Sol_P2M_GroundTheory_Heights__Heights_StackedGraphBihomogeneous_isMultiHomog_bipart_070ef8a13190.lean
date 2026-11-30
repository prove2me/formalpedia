-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_StackedGraphBihomogeneous_isMultiHomog_bipart_070ef8a13190
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:54:40.871845+00:00
-- url     : https://prove2.me/submissions/1d285b60-38ce-444b-93d0-1badb78dd2c7

import Mathlib
import Definitions.hex_73.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLead
import Definitions.hex_77.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedGraphBihomog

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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.StackedGraphBihomogeneous
variable {T : Type} [Fintype T]
namespace GroundTheory.Heights₂.Heights.StackedGraphBihomogeneous
theorem _root_.solution (f : MRing (stackedBlocks T)) (p : ℕ × ℕ) :
    IsMultiHomog (bipart f p) (bidegree p.1 p.2) := by
  classical
  intro m hm κ
  obtain ⟨m', hm', hmm'⟩ := Finset.mem_biUnion.mp (support_sum hm)
  obtain rfl : m = m' := Finset.mem_singleton.mp (support_monomial_subset hmm')
  have hp : bideg m = p := (Finset.mem_filter.mp hm').2
  rcases κ with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
  · exact congrArg Prod.fst hp
  · exact congrArg Prod.snd hp
end GroundTheory.Heights₂.Heights.StackedGraphBihomogeneous
