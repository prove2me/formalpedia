-- Prove2me | Theorems.hex_0e.hex_99.Thm_GlobalTheory_OrbitUnfold_natCard_stabilizer_smul
-- name    : GlobalTheory.OrbitUnfold.natCard_stabilizer_smul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:47:31.180216+00:00
-- url     : https://prove2.me/theorems/0e99975f-7013-5387-8eb9-ac3a1b7323eb
-- title:
--   Orbit Unfold: nat Card stabilizer smul
-- statement:
--   The Orbit Unfold construction uses the nat Card stabilizer smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrbitSumsOverConjugacyClasses.lean#L83-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrbitSumsOverConjugacyClasses.lean#L83-L88

import Mathlib
import Definitions.hex_32.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumOrbitsEqFinsumConjClasses
import Definitions.hex_b9.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitSumsOverConjugacyClasses
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MulAction
open GlobalTheory GlobalTheory.OrbitUnfold
variable {Γ Y : Type} [Group Γ] [MulAction Γ Y]

theorem GlobalTheory.OrbitUnfold.natCard_stabilizer_smul (η : Γ) (y : Y) :
    Nat.card (stabilizer Γ (η • y)) = Nat.card (stabilizer Γ y) := by sorry
