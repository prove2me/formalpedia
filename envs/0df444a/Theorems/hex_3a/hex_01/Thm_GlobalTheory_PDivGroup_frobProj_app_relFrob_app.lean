-- Prove2me | Theorems.hex_3a.hex_01.Thm_GlobalTheory_PDivGroup_frobProj_app_relFrob_app
-- name    : GlobalTheory.PDivGroup.frobProj_app_relFrob_app
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T17:08:32.785418+00:00
-- url     : https://prove2.me/theorems/3a014520-70f4-57df-ac43-de1147846bb1
-- title:
--   PDiv Group: frob Proj app rel Frob app
-- statement:
--   The PDiv Group construction uses the frob Proj app rel Frob app property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigExtMapRelFrobCompRigOfOmega.lean#L115-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigExtMapRelFrobCompRigOfOmega.lean#L115-L123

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

theorem GlobalTheory.PDivGroup.frobProj_app_relFrob_app (n : ℕ) (x : (frobTwist h G).A n) :
    (frobProj h G).app n ((relFrob h G).app n x) = x ^ p := by sorry
