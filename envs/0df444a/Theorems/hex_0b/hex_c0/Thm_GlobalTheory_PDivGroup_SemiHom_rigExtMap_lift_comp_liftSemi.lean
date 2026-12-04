-- Prove2me | Theorems.hex_0b.hex_c0.Thm_GlobalTheory_PDivGroup_SemiHom_rigExtMap_lift_comp_liftSemi
-- name    : GlobalTheory.PDivGroup.SemiHom.rigExtMap_lift_comp_liftSemi
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T11:12:43.101152+00:00
-- url     : https://prove2.me/theorems/0bc0f4fd-d09c-5376-b472-2c6ccb88a360
-- title:
--   Semi Hom: rig Ext Map lift comp lift Semi
-- statement:
--   The Semi Hom construction uses the rig Ext Map lift comp lift Semi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigExtMapRelFrobCompRigOfOmega.lean#L79-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigExtMapRelFrobCompRigOfOmega.lean#L79-L88

import Mathlib
import Definitions.hex_f6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobTwistBaseChangeHomApp
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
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

theorem GlobalTheory.PDivGroup.SemiHom.rigExtMap_lift_comp_liftSemi [Algebra R S] {G : PDivGroup p R} {G' : PDivGroup p S}
    (s : SemiHom (algebraMap R S) G' G) :
    rigExtMap s.lift ∘ₗ liftSemi (G.toBase S).rig = liftSemi s.rig := by sorry
