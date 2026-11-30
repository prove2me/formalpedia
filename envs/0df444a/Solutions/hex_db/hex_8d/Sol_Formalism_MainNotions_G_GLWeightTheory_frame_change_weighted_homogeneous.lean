-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.frame_change_weighted_homogeneous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:16:24.452137+00:00
-- url     : https://prove2.me/submissions/c23c533d-08e4-4db7-bb7f-b3edf1d4aa3f

import Definitions.hex_6b.hex_e9.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_EBeta
import Definitions.hex_26.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_FrameChangePreservesMultidegree
import Theorems.hex_5f.hex_91.Thm_Formalism_MainNotions_G_GLWeightTheory_letter_weight_eq_multidegree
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
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution {R : Type} [CommRing R] {ι : Type} [Fintype ι] {r : ℕ} (LL : Letters ι) (S : Set ι)
    {k1 : Type} [CommRing k1] (j : R →+* k1) (g0 g0inv : Matrix (Fin r) (Fin r) k1) (i : ι) (n : ℕ)
    (G : MvPolynomial (ι × Fin r) R) (hG : ∀ m ∈ G.support, multideg m i = n) :
    IsWeightedHomogeneous (letterDegreeWeight i) (eBeta LL S j g0 g0inv G) n := by
  classical
  rw [G.as_sum, map_sum]
  apply IsWeightedHomogeneous.sum
  intro m hm
  rw [eBeta, eval₂Hom_monomial, RingHom.comp_apply]
  apply IsWeightedHomogeneous.C_mul
  rw [← hG m hm, ← letter_weight_eq_multidegree, Finsupp.weight_apply]
  apply IsWeightedHomogeneous.prod
  intro v _
  apply IsWeightedHomogeneous.pow
  split_ifs
  · exact IsWeightedHomogeneous.sum _ _ _ fun a _ => (isWeightedHomogeneous_X k1 (letterDegreeWeight i) (v.1, a)).C_mul _
  · exact IsWeightedHomogeneous.sum _ _ _ fun a _ => (isWeightedHomogeneous_X k1 (letterDegreeWeight i) (v.1, a)).C_mul _
  · exact isWeightedHomogeneous_X k1 (letterDegreeWeight i) v
end Formalism.MainNotions.G.GLWeightTheory
