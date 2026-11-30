-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_interSum_single_eq_2e6b3b16db8c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T21:09:31.447397+00:00
-- url     : https://prove2.me/submissions/4a5f32c2-a0c3-435b-b901-2bf05d49fc69

import Mathlib
import Definitions.hex_f1.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_StatementsFibreHilbertFlat
import Definitions.hex_bd.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_StatementsFibreSectionsFlat
import Definitions.hex_35.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExtendTwist
import Definitions.hex_44.hex_7e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PFibreHilbertFlat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial Filter
noncomputable section
universe u w
namespace GroundTheory.Heights₂.Heights.Kleiman
theorem _root_.solution {R : Type*} [CommRing R] {Ω : Type w} [Field Ω] [Algebra R Ω] {N : ℕ}
    {x : Fin (N + 1) → Ω} (pp : Ideal (Poly R N)) (L : SubSystem R x Ω) (c : ℕ) :
    interSum pp ![L] c = restrLen pp (L.twist (twistSys R x (c : ℤ))) - restrLen pp (twistSys R x (c : ℤ)) := by
  have huniv : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide
  have h0 : tensorSub ![L] ∅ = twistSys R x 0 := rfl
  have h1 : tensorSub ![L] {0} = (twistSys R x 0).twist L := rfl
  rw [interSum, huniv, Finset.sum_pair (by decide), h0, h1, twistSys_zero_twist, twistSys_zero_twist]
  simp only [Finset.card_empty, Finset.card_singleton, Nat.sub_zero, Nat.sub_self, pow_one, pow_zero]
  ring
end GroundTheory.Heights₂.Heights.Kleiman
