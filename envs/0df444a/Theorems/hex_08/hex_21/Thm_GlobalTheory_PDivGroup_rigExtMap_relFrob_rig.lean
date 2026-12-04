-- Prove2me | Theorems.hex_08.hex_21.Thm_GlobalTheory_PDivGroup_rigExtMap_relFrob_rig
-- name    : GlobalTheory.PDivGroup.rigExtMap_relFrob_rig
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:05:44.421666+00:00
-- url     : https://prove2.me/theorems/0821e098-8507-5f54-8a95-9a026241ac78
-- title:
--   PDiv Group: rig Ext Map rel Frob rig
-- statement:
--   The PDiv Group construction uses the rig Ext Map rel Frob rig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigExtMapRelFrobCompRigOfOmega.lean#L255-L259
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigExtMapRelFrobCompRigOfOmega.lean#L255-L259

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
variable (h : (p : R) = 0) (G : PDivGroup p R)
variable {G}
variable (G)

theorem GlobalTheory.PDivGroup.rigExtMap_relFrob_rig (x : G.RigExt) :
    rigExtMap (relFrob h G) ((frobProj h G).rig x) = (absFrob h G).rig x := by sorry
