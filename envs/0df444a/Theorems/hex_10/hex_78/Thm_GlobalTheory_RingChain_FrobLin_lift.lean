-- Prove2me | Theorems.hex_10.hex_78.Thm_GlobalTheory_RingChain_FrobLin_lift
-- name    : GlobalTheory.RingChain.FrobLin.lift
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:02:59.196786+00:00
-- url     : https://prove2.me/theorems/107802fa-8ca3-5249-bb2b-5516f6c92f8b
-- title:
--   Frob Lin: lift
-- statement:
--   The Frob Lin construction uses the lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFrob.lean#L46-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFrob.lean#L46-L64

import Mathlib
import Definitions.hex_d0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingRChain
import Definitions.hex_fd.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrob
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift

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

theorem GlobalTheory.RingChain.FrobLin.lift (f : A →+* A ⧸ Ideal.span {(p : A)}) (hf : ∀ a, f a = Ideal.Quotient.mk _ (a ^ q)) (τ : M →+ N)
    (hp : ∀ y : N, (p : A) • y = 0) (hτ : ∀ (a : A) (x : M), τ (a • x) = a ^ q • τ x) :
    ∃ u : (ModuleCat.extendScalars f).obj (ModuleCat.of A M) →+ N,
      ∀ (a : A) (x : M), u ((Ideal.Quotient.mk _ a : A ⧸ Ideal.span {(p : A)}) ⊗ₜ[A, f] x) = a • τ x := by sorry
