-- Prove2me | Theorems.hex_09.hex_b2.Thm_GlobalTheory_PDivGroup_rigExtMap_relFrob_comp_rigOfOmega
-- name    : GlobalTheory.PDivGroup.rigExtMap_relFrob_comp_rigOfOmega
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:07:25.752511+00:00
-- url     : https://prove2.me/theorems/09b2eec9-464a-5825-a654-1ee68377fef6
-- title:
--   PDiv Group: rig Ext Map rel Frob comp rig Of Omega
-- statement:
--   The PDiv Group construction uses the rig Ext Map rel Frob comp rig Of Omega property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigExtMapRelFrobCompRigOfOmega.lean#L232-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigExtMapRelFrobCompRigOfOmega.lean#L232-L236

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

theorem GlobalTheory.PDivGroup.rigExtMap_relFrob_comp_rigOfOmega :
    rigExtMap (relFrob h G) ∘ₗ (frobTwist h G).rigOfOmega = 0 := by sorry
