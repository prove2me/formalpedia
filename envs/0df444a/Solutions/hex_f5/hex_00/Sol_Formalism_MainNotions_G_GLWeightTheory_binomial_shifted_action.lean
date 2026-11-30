-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.binomial_shifted_action
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:16:11.387577+00:00
-- url     : https://prove2.me/submissions/66a3fbf9-d5e1-41ae-af98-5ea69b78b47a

import Definitions.hex_43.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_NontrivialIsotypicWeightZeroKilled
import Definitions.hex_6b.hex_84.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MemWeightSpaceIffDiagonalEigen
import Theorems.hex_92.hex_a1.Thm_Formalism_MainNotions_G_GLWeightTheory_binomial_polynomial_acts_by_choose
import Theorems.hex_0c.hex_0e.Thm_Formalism_MainNotions_G_GLWeightTheory_action_mul_const
import Theorems.hex_cf.hex_b0.Thm_Formalism_MainNotions_G_GLWeightTheory_action_finset_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution [CharZero K] (E : GLOps n K V) (a : Fin n) (m k : ℕ) :
    ActsByIntegralPolynomial E a (fun z => Ring.choose (z + (m : ℤ)) k) := by
  have h : (fun z : ℤ => Ring.choose (z + (m : ℤ)) k) = fun z =>
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k, Ring.choose z ij.1 * Ring.choose (m : ℤ) ij.2 := by
    funext z
    exact Ring.add_choose_eq k (Commute.all z (m : ℤ))
  rw [h]
  exact action_finset_sum _ _ fun ij _ => action_mul_const (binomial_polynomial_acts_by_choose E a ij.1) _
end Formalism.MainNotions.G.GLWeightTheory
