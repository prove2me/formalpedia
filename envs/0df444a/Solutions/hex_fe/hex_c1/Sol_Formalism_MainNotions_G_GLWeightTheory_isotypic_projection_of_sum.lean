-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.isotypic_projection_of_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:36:05.200761+00:00
-- url     : https://prove2.me/submissions/0c96516a-24da-4370-9dac-70582e03e5a7

import Definitions.hex_63.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_StableSubspaceCompleteReducibility
import Definitions.hex_68.hex_f5.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicProjectionCommutesOperators

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (E : GLOps n K V)
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (e : (Fin n → ℤ) → Module.End K V) (he : ∀ mu, IsIsoProj E mu (e mu))
    (f : (Fin n → ℤ) →₀ V) (hf : ∀ ν, f ν ∈ isoSub E ν) (mu : Fin n → ℤ) :
    e mu (f.sum fun _ y => y) = f mu := by
  rw [map_finsuppSum, Finsupp.sum_eq_single mu]
  · exact (he mu).1 _ (hf mu)
  · intro ν _ hne
    exact (he mu).2 ν hne _ (hf ν)
  · intro _
    exact map_zero _
end Formalism.MainNotions.G.GLWeightTheory
