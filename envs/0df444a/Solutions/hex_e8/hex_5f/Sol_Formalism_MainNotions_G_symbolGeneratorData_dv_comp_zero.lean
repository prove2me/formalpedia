-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.dv_comp_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:51:55.12674+00:00
-- url     : https://prove2.me/submissions/cbd37ae7-5f86-45d9-95e2-173bb5424476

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
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι] {n : ℕ}
namespace Formalism.MainNotions.G.symbolGeneratorData
theorem _root_.solution (ψ : MvPolynomial (ι × Fin n) R) (d : ι → ℕ)
    (h : ∀ m ∈ ψ.support, (fun i => multideg m i) ≠ d) : multidegreeComponent d ψ = 0 := by
  unfold multidegreeComponent
  apply Finset.sum_eq_zero
  intro m hm
  have hm' := (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).1 hm
  exact absurd hm'.2 (h m hm'.1)
end Formalism.MainNotions.G.symbolGeneratorData
