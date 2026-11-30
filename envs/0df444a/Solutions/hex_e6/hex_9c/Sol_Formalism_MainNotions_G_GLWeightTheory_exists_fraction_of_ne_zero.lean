-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.exists_fraction_of_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T09:09:44.484851+00:00
-- url     : https://prove2.me/submissions/e9e8ce3d-a1c2-4e79-9c32-e03ffa31e175

import Definitions.hex_b6.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_FockLatticeFiniteSpanning
import Definitions.hex_a4.hex_57.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ValuationNonnegIffIntegral
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (x : KK O) (hx : x ≠ 0) : ∃ a b : O, a ≠ 0 ∧ b ≠ 0 ∧
    x * algebraMap O (KK O) b = algebraMap O (KK O) a := by
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors O) x
  have hb0 : (b : O) ≠ 0 := nonZeroDivisors.ne_zero b.2
  refine ⟨a, b, ?_, hb0, hab⟩
  rintro rfl
  rw [map_zero] at hab
  have hb' : algebraMap O (KK O) b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective O (KK O))).2 hb0
  exact hx ((mul_eq_zero.1 hab).resolve_right hb')
end Formalism.MainNotions.G.GLWeightTheory
