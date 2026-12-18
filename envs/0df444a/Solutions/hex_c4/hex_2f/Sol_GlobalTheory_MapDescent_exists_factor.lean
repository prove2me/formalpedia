-- Prove2me | solution 1 for GlobalTheory.MapDescent.exists_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:55:44.409148+00:00
-- url     : https://prove2.me/submissions/6dcbca40-8ce1-4e44-a274-35fc313824e3

import Mathlib
import Definitions.hex_d0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingRChain
import Definitions.hex_b5.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisibilityLatticeDescendsIntegralExtStatement
import Definitions.hex_97.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenerators
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory.RingChain GlobalTheory.PerfdLat
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.MapDescent
namespace GlobalTheory.MapDescent
theorem _root_.solution {A' B M' N' N : Type} [CommRing A'] [CommRing B] {g : A' →+* B} [AddCommGroup M'] [Module A' M']
    [AddCommGroup N'] [Module A' N'] [AddCommGroup N] [Module B N] (F : M' →ₛₗ[g] N) (ι : N' →ₛₗ[g] N)
    (hι : Function.Injective ι) (hF : ∀ x, ∃ y, ι y = F x) : ∃ f : M' →ₗ[A'] N', ∀ x, ι (f x) = F x := by
  choose f hf using hF
  exact ⟨{ toFun := f
           map_add' := fun x y => hι (by rw [map_add, hf, hf, hf, map_add])
           map_smul' := fun a x => hι (by rw [RingHom.id_apply, map_smulₛₗ, hf, hf, map_smulₛₗ]) }, hf⟩
end GlobalTheory.MapDescent
