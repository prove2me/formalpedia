-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.exterior_sign_mem_filtration
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:55:23.080275+00:00
-- url     : https://prove2.me/submissions/5cabed86-aa09-4a3c-b9f6-82425bc1e1a6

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
open Formalism.MainNotions.G.GLWeightTheory
variable {n : ℕ} {Q : Type*} [CommRing Q] (Fl : flt_Fil Q)
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution {s : ℤ} {y : Q} (hy : y ∈ Fl.F s) (J : Finset (Fin n)) (m : Fin n) : exteriorSign Q J m * y ∈ Fl.F s := by
  unfold exteriorSign
  rcases neg_one_pow_eq_or Q (J.filter fun j => m < j).card with h | h <;> rw [h]
  · rwa [one_mul]
  · rw [neg_one_mul]; exact (Fl.F s).neg_mem hy
end Formalism.MainNotions.LemmaBAlt
