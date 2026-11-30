-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.smooth_vectors_intertwiner_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:20:41.086368+00:00
-- url     : https://prove2.me/submissions/a8839226-b5d0-4188-9309-8a920a8cd313

import Definitions.hex_de.hex_94.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_ExistsTowerOfLocalSetting
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_51.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_OrderedAtRanksOfPositionChange
import Theorems.hex_d3.hex_44.Thm_Formalism_MainNotions_LeviCoordinates_intertwiner_symm_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ContDiff
open Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.BasicNotions
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup H']
  [InnerProductSpace ℂ H']
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (σ : CayleySignature.Mat k r → (H →L[ℂ] H)) (σ' : CayleySignature.Mat k r → (H' →L[ℂ] H')) (U : H ≃ₗᵢ[ℂ] H')
    (hU : ∀ g ∈ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk k r), ∀ x, U (σ g x) = σ' g (U x))
    {x' : H'} (hx : x' ∈ smoothVecs (k := k) (r := r) σ') : U.symm x' ∈ smoothVecs (k := k) (r := r) σ := by
  intro g₀ hg₀
  obtain ⟨Uo, F, hO, hmem, hF, hEq⟩ := hx g₀ hg₀
  refine ⟨Uo, fun g => U.symm (F g), hO, hmem, ?_, fun g hg hin => ?_⟩
  · exact ((U.symm.contDiff).restrict_scalars ℝ).comp_contDiffOn hF
  · have h1 : σ' g x' = F g := hEq g hg hin
    show σ g (U.symm x') = U.symm (F g)
    rw [intertwiner_symm_apply σ σ' U hU g hin, h1]
end Formalism.MainNotions.LeviCoordinates
