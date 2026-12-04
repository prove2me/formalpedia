-- Prove2me | Theorems.hex_23.hex_ec.Thm_P2M_GlobalTheory_LeviCut_GridProof_keeps_range__ab5a2450df36
-- name    : P2M_GlobalTheory_LeviCut_GridProof_keeps_range__ab5a2450df36
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:12:03.900828+00:00
-- url     : https://prove2.me/theorems/23ecb708-d0ad-5a2c-8d1d-8d247ee1c819
-- title:
--   P2 M Global Theory Levi Cut Grid Proof keeps range  ab5a2450df36: P2 M Global Theory Levi Cut Grid Proof keeps range  ab5a2450df36
-- statement:
--   The P2 M Global Theory Levi Cut Grid Proof keeps range  ab5a2450df36 construction uses the P2 M Global Theory Levi Cut Grid Proof keeps range  ab5a2450df36 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GridInvarianceOfRankOneTwo.lean#L154-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GridInvarianceOfRankOneTwo.lean#L154-L159

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_ef.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutatorPowOfCommutatorEqSmul
import Definitions.hex_6c.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridInvarianceOfRankOneTwo
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LeviCut
noncomputable section
open GlobalTheory GlobalTheory.LeviCut GlobalTheory.LeviCut.GridProof
variable {W : Type} [AddCommGroup W] [Module ℚ W]
variable {N : ℕ} {D : ℕ → ℕ → Module.End ℚ W}

theorem P2M_GlobalTheory_LeviCut_GridProof_keeps_range__ab5a2450df36 {P : W → Prop} (h : ℕ → Module.End ℚ W) (s n : ℕ)
    (hm : ∀ m, s ≤ m → m < s + n → Keeps P (h m)) : Keeps P ((List.range' s n).map h).prod := by sorry

alias «GlobalTheory».«LeviCut».«GridProof».«keeps_range'» := P2M_GlobalTheory_LeviCut_GridProof_keeps_range__ab5a2450df36
