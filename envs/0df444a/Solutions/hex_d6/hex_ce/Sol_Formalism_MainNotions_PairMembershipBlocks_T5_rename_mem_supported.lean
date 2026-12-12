-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.T5.rename_mem_supported
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T07:13:09.964409+00:00
-- url     : https://prove2.me/submissions/6c9e9f65-e209-49b0-be64-56d5471179c8

import Definitions.hex_63.hex_94.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_TensZeroRight
import Definitions.hex_2e.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembVB
import Definitions.hex_52.hex_d0.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_FrameZeroLe
import Definitions.hex_04.hex_cf.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_RenameMemSupported

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.PairMembershipBlocks.T5
namespace Formalism.MainNotions.PairMembershipBlocks.T5
theorem _root_.solution {σ τ R : Type*} [CommSemiring R] (f : σ → τ) (s : Set σ) (t : Set τ)
    (hst : ∀ v ∈ s, f v ∈ t) (A : MvPolynomial σ R) (hA : A ∈ supported R s) : rename f A ∈ supported R t := by
  rw [mem_supported] at hA ⊢
  intro w hw
  have h1 := vars_rename f A (Finset.mem_coe.1 hw)
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 h1
  exact hst v (hA (Finset.mem_coe.2 hv))
end Formalism.MainNotions.PairMembershipBlocks.T5
