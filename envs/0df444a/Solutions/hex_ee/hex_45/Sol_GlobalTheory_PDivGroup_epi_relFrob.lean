-- Prove2me | solution 1 for GlobalTheory.PDivGroup.epi_relFrob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T19:36:03.034397+00:00
-- url     : https://prove2.me/submissions/08db341f-bebd-4962-8869-81deaf0c7b3b

import Mathlib
import Definitions.hex_f6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobTwistBaseChangeHomApp
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Theorems.hex_8f.hex_92.Thm_GlobalTheory_PDivGroup_eq_zero_of_prime_smul_eq_zero
import Theorems.hex_9b.hex_b6.Thm_GlobalTheory_PDivGroup_verschiebung_comp_relFrob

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
theorem _root_.solution : Epi (relFrob h G) :=
  Preadditive.epi_of_cancel_zero _ fun g e => eq_zero_of_prime_smul_eq_zero (by
    rw [← Category.id_comp g, ← Linear.smul_comp, ← verschiebung_comp_relFrob, Category.assoc, e,
      Limits.comp_zero])
end GlobalTheory.PDivGroup
