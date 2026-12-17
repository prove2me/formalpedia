-- Prove2me | solution 1 for GlobalTheory.RingChain.FrobLin.tmul_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:08:37.244238+00:00
-- url     : https://prove2.me/submissions/1dd94724-f27a-4426-81f6-51b2ce8dda21

import Mathlib
import Definitions.hex_d0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingRChain
import Definitions.hex_fd.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrob
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_c2.hex_25.Thm_GlobalTheory_ShFam_Pad_HTBound_Rep_map_mul
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.RingChain GlobalTheory.PerfdLat
open scoped TensorProduct Pointwise ChangeOfRings
open GlobalTheory GlobalTheory.RingChain GlobalTheory.RingChain.FrobLin
variable {A : Type} [CommRing A]
variable {p q : ℕ} {M N N' : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [AddCommGroup N'] [Module A N']
namespace GlobalTheory.RingChain.FrobLin
theorem _root_.solution (f : A →+* A ⧸ Ideal.span {(p : A)}) (hf : ∀ a, f a = Ideal.Quotient.mk _ (a ^ q)) (a b : A) (x : M) :
    ((Ideal.Quotient.mk _ b : A ⧸ Ideal.span {(p : A)}) ⊗ₜ[A, f] (a • x) :
      (ModuleCat.extendScalars f).obj (ModuleCat.of A M)) =
      (Ideal.Quotient.mk _ (a ^ q * b) : A ⧸ Ideal.span {(p : A)}) ⊗ₜ[A, f] x := by
  let X : ModuleCat A := (ModuleCat.restrictScalars f).obj (ModuleCat.of _ (A ⧸ Ideal.span {(p : A)}))
  let k : A → X := fun r => (Ideal.Quotient.mk _ r : A ⧸ Ideal.span {(p : A)})
  have hs : ∀ r s : A, r • k s = k (r ^ q * s) := fun r s => by
    change f r * Ideal.Quotient.mk _ s = Ideal.Quotient.mk _ _
    rw [hf, map_mul]
  change k b ⊗ₜ[A] (a • x) = k _ ⊗ₜ[A] x
  rw [← hs, TensorProduct.smul_tmul]
end GlobalTheory.RingChain.FrobLin
