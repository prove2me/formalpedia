-- Prove2me | Theorems.hex_39.hex_db.Thm_GlobalTheory_PDivGroup_rigExtMap_verschiebung_absFrob_rig
-- name    : GlobalTheory.PDivGroup.rigExtMap_verschiebung_absFrob_rig
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T12:56:45.019677+00:00
-- url     : https://prove2.me/theorems/39dba71e-f77c-5a1e-ae3c-3c27942fb3e4
-- title:
--   PDiv Group: rig Ext Map verschiebung abs Frob rig
-- statement:
--   The PDiv Group construction uses the rig Ext Map verschiebung abs Frob rig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VerschiebungFrobeniusKernelRange.lean#L79-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VerschiebungFrobeniusKernelRange.lean#L79-L84

import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_39.hex_e4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsUniquePairsToTower_c0fcb6aee1943f7a
import Definitions.hex_a1.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneRanksFieldCharPStatement
import Definitions.hex_d1.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneModulesFreeFiniteStatement
import Definitions.hex_92.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPullbackBasisStatement
import Definitions.hex_ed.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerschiebungFrobeniusKernelRange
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
open CategoryTheory TensorProduct IsLocalRing
open GlobalTheory
open GlobalTheory.PDivGroup
open PDiv
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
variable (h : (p : R) = 0) (G : PDivGroup p R)

theorem GlobalTheory.PDivGroup.rigExtMap_verschiebung_absFrob_rig (x : G.RigExt) :
    rigExtMap (verschiebung h G) ((absFrob h G).rig x) = 0 := by sorry
