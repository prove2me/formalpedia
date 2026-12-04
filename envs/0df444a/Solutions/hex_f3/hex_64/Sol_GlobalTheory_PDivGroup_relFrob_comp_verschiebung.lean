-- Prove2me | solution 1 for GlobalTheory.PDivGroup.relFrob_comp_verschiebung
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T19:07:58.526421+00:00
-- url     : https://prove2.me/submissions/5d456042-25b0-448d-bfc4-f729be0bbaee

import Mathlib
import Definitions.hex_f6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobTwistBaseChangeHomApp
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Theorems.hex_58.hex_4c.Thm_GlobalTheory_PDivGroup_prime_smul_id_app
import Theorems.hex_d0.hex_d2.Thm_GlobalTheory_PDivGroup_relFrob_app_verschiebung_app
import Theorems.hex_92.hex_b5.Thm_Reformulated_AutPerF_Acris_hom_ext
import Theorems.hex_2e.hex_d8.Thm_Reformulated_AutPerF_BdR_hom_ext
import Theorems.hex_f9.hex_59.Thm_Reformulated_AutPerF_Bst_hom_ext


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
namespace GlobalTheory.PDivGroup
theorem _root_.solution : relFrob h G ≫ verschiebung h G = (p : ℤ_[p]) • 𝟙 G :=
  hom_ext fun n => BialgHom.ext fun a =>
    (relFrob_app_verschiebung_app h G n a).trans (prime_smul_id_app G n a).symm
end GlobalTheory.PDivGroup
