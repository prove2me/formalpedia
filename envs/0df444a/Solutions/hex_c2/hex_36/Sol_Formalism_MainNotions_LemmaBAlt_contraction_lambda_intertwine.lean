-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.contraction_lambda_intertwine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:01:43.72055+00:00
-- url     : https://prove2.me/submissions/5582f30a-d1a5-45dd-9548-84b6b98a42c0

import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
import Definitions.hex_b9.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ComponentsInFiltrationContractionSingle
import Theorems.hex_b9.hex_69.Thm_Formalism_MainNotions_LemmaBAlt_lambda_contraction_conjugate
import Theorems.hex_a4.hex_33.Thm_Formalism_MainNotions_LemmaBAlt_conjugate_operator_sum
import Theorems.hex_2e.hex_c2.Thm_Formalism_MainNotions_LemmaBAlt_right_contraction_eq_sum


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
variable {n : ℕ} {P : Type*} [CommRing P]
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution (u v : Fin n → P) (θ θ' : P) (hθ : θ * θ' = 1) (hd : ∑ m, u m * v m = 1) (x : Fin n → P)
    (K : Finset (Fin n) → P) :
    contrR (fun m => x m + (θ' - 1) * u m * ∑ b, v b * x b) (lambdaOperator u v θ K) = lambdaOperator u v θ (contrR x K) := by
  rw [right_contraction_eq_sum, right_contraction_eq_sum]
  exact conjugate_operator_sum (exteriorContraction P) (lambdaOperator u v θ) v u (θ' - 1) (fun b => lambda_contraction_conjugate u v θ θ' hθ hd b) x K
end Formalism.MainNotions.LemmaBAlt
