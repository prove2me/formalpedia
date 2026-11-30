-- Prove2me | solution 1 for GlobalTheory.PFunBoundary.continuousAt_of_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:10:30.296352+00:00
-- url     : https://prove2.me/submissions/ca8744da-0f6a-49d7-9993-7eda92af9ae1

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_fa.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundarySublevelClosureComplement

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt
open scoped ENNReal
open GlobalTheory GlobalTheory.PFunBoundary
open Filter Topology
namespace GlobalTheory.PFunBoundary
theorem _root_.solution {e : ℕ} {X : Type} [TopologicalSpace X] {β : Type*}
    [TopologicalSpace β] (ψ : OpenPartialHomeomorph X (Fin e → ℂ)) {x : X} (hx : x ∈ ψ.source)
    (f : X → β) (h : ContinuousAt (f ∘ ψ.symm) (ψ x)) : ContinuousAt f x := by
  have h' : ContinuousAt ((f ∘ ψ.symm) ∘ ψ) x := h.comp (ψ.continuousAt hx)
  refine h'.congr ?_
  filter_upwards [ψ.eventually_left_inverse hx] with y hy
  simp [Function.comp, hy]
end GlobalTheory.PFunBoundary
