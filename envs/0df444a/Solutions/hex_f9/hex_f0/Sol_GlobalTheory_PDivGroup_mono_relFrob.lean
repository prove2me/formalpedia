-- Prove2me | solution 1 for GlobalTheory.PDivGroup.mono_relFrob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T19:35:33.305729+00:00
-- url     : https://prove2.me/submissions/29560ac5-5ddd-4e17-8c9d-54317d351de1

import Mathlib
import Definitions.hex_f6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobTwistBaseChangeHomApp
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Theorems.hex_8f.hex_92.Thm_GlobalTheory_PDivGroup_eq_zero_of_prime_smul_eq_zero
import Theorems.hex_f3.hex_64.Thm_GlobalTheory_PDivGroup_relFrob_comp_verschiebung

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
open TensorProduct Coalgebra Bialgebra WithConv CategoryTheory
open GlobalTheory
open GlobalTheory.PDivGroup
open PDiv
variable {p : ℕ} [hp : Fact p.Prime] {R S : Type} [CommRing R] [CommRing S]
variable (h : (p : R) = 0) (G : PDivGroup p R)
variable {G}
namespace GlobalTheory.PDivGroup
theorem _root_.solution : Mono (relFrob h G) :=
  Preadditive.mono_of_cancel_zero _ fun g e => eq_zero_of_prime_smul_eq_zero (by
    rw [← Category.comp_id g, ← Linear.comp_smul, ← relFrob_comp_verschiebung h, ← Category.assoc, e,
      Limits.zero_comp])
end GlobalTheory.PDivGroup
