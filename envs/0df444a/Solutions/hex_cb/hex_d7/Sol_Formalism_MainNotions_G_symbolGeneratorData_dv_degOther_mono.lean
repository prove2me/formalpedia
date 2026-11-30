-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.dv_degOther_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:40:20.914322+00:00
-- url     : https://prove2.me/submissions/2cd5799f-6d76-4d53-be41-dd37b2d04d59

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_16.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_DvDegOtherMono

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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {R0 : Type} [CommRing R0] [IsDomain R0] {ι : Type} [Fintype ι] {r : ℕ} [NeZero r]
namespace Formalism.MainNotions.G.symbolGeneratorData
theorem _root_.solution (LL : Letters ι) (S : Set ι) (A : Fin r → ι) (d d' : ι → ℕ) (h : ∀ i, d' i ≤ d i) :
    otherVectorDegree LL S A d' ≤ otherVectorDegree LL S A d := by
  unfold otherVectorDegree
  apply Finset.sum_le_sum
  intro i _
  split_ifs
  · exact h i
  · exact le_rfl
end Formalism.MainNotions.G.symbolGeneratorData
