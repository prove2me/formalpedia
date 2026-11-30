-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.md_wh_rename
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:55:21.358743+00:00
-- url     : https://prove2.me/submissions/f899399c-b9a0-463c-b3df-c5e72fde841b

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_4c.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_MdWeightMapDomain
import Theorems.hex_30.hex_81.Thm_Formalism_MainNotions_G_symbolGeneratorData_md_weight_mapDomain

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
variable {R : Type} [CommRing R] {ι ι' : Type} {n : ℕ}
namespace Formalism.MainNotions.G.symbolGeneratorData
theorem _root_.solution {σ τ M : Type*} [AddCommMonoid M] (f : σ → τ) (w : τ → M) {P : MvPolynomial σ R} {d : M}
    (h : IsWeightedHomogeneous (w ∘ f) P d) : IsWeightedHomogeneous w (rename f P) d := by
  rw [P.as_sum, map_sum]
  apply IsWeightedHomogeneous.sum
  intro m hm
  rw [rename_monomial]
  apply isWeightedHomogeneous_monomial
  rw [md_weight_mapDomain]
  exact h (mem_support_iff.1 hm)
end Formalism.MainNotions.G.symbolGeneratorData
