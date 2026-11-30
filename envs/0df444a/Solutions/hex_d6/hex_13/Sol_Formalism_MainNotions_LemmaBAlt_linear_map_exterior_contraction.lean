-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.linear_map_exterior_contraction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:11:55.601148+00:00
-- url     : https://prove2.me/submissions/9423640c-0aa7-4929-a009-f1ec6028b479

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Theorems.hex_a2.hex_29.Thm_Formalism_MainNotions_LemmaBAlt_exterior_contraction_apply
import Theorems.hex_41.hex_d7.Thm_Formalism_MainNotions_LemmaBAlt_linear_map_exterior_sign_mul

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
variable {R : Type*} [CommRing R] {N n : ℕ} (LL : Letters (Fin N))
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution (D : MvPolynomial (Fin N × Fin n) R →ₗ[R] MvPolynomial (Fin N × Fin n) R) (m : Fin n)
    (K : Finset (Fin n) → MvPolynomial (Fin N × Fin n) R) (J : Finset (Fin n)) :
    D (exteriorContraction _ m K J) = exteriorContraction _ m (fun J => D (K J)) J := by
  rw [exterior_contraction_apply, exterior_contraction_apply]
  split_ifs
  · exact map_zero D
  · exact linear_map_exterior_sign_mul D J m _
end Formalism.MainNotions.LemmaBAlt
