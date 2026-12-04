-- Prove2me | solution 1 for GlobalTheory.PDivGroup.rigExtMap_relFrob_comp_liftSemi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T17:09:32.282597+00:00
-- url     : https://prove2.me/submissions/5d4164db-6a85-4455-b7e7-222cff6cbe84

import Mathlib
import Definitions.hex_f6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobTwistBaseChangeHomApp
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Theorems.hex_0b.hex_c0.Thm_GlobalTheory_PDivGroup_SemiHom_rigExtMap_lift_comp_liftSemi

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
variable (G)
namespace GlobalTheory.PDivGroup
theorem _root_.solution :
    letI := (frobRing h).toAlgebra
    rigExtMap (relFrob h G) ∘ₗ liftSemi (R := R) (R' := R) (frobProj h G).rig =
      liftSemi (R := R) (R' := R) (absFrob h G).rig :=
  letI := (frobRing h).toAlgebra
  SemiHom.rigExtMap_lift_comp_liftSemi (R := R) (S := R) (absFrob h G)
end GlobalTheory.PDivGroup
