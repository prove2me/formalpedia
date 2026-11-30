-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.twist_substitution_weighted_homog
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:54:39.752151+00:00
-- url     : https://prove2.me/submissions/f8f12190-a158-467e-b76a-15497db712a7

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_24.hex_9f.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_twist_variable_weighted_homogeneous
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution {R : Type} [CommRing R] {ι : Type} {n : ℕ} (LL : Letters ι) (S : Set ι) (j : Fin n)
    (m : ι × Fin n →₀ ℕ) (c : R) :
    IsWeightedHomogeneous letterWeight (twistSub (R := R) LL S j (monomial m c)) (Finsupp.weight letterWeight m) := by
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
  have h1 : IsWeightedHomogeneous (letterWeight (ι := ι) (n := n)) (twistSub (R := R) LL S j (C c)) 0 := by
    unfold twistSub
    rw [eval₂Hom_C]
    exact isWeightedHomogeneous_C _ _
  have h2 := IsWeightedHomogeneous.prod m.support (fun v => twistSub (R := R) LL S j (X v ^ m v))
    (fun v => m v • (letterWeight v : ι → ℕ)) (w := letterWeight) (fun v _ => by
      rw [map_pow]; exact (twist_variable_weighted_homogeneous LL S j v).pow (m v))
  have h3 := h1.mul h2
  rw [zero_add] at h3
  rw [Finsupp.weight_apply, Finsupp.sum]
  exact h3
end Formalism.MainNotions.G.WittFrameLocaliserOrders
