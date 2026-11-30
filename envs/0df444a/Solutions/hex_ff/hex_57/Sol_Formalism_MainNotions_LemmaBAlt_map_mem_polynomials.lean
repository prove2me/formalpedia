-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.map_mem_polynomials
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:12:20.677022+00:00
-- url     : https://prove2.me/submissions/e5ceb5fc-9dd4-4b05-af9d-d850d3418b59

import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
import Definitions.hex_b9.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ComponentsInFiltrationContractionSingle

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable {N n : ℕ} (LL : Letters (Fin N)) (B : Fin N → ℕ)
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R') {G : MvPolynomial (Fin N × Fin n) R}
    (hG : G ∈ Pol R n B) : MvPolynomial.map φ G ∈ Pol R' n B := by
  unfold Pol at hG ⊢
  rw [MvPolynomial.mem_restrictSupport_iff] at hG ⊢
  exact (Finset.coe_subset.2 (MvPolynomial.support_map_subset φ G)).trans hG
end Formalism.MainNotions.LemmaBAlt
