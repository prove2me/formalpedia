-- Prove2me | Theorems.hex_36.hex_72.Thm_P2M_GlobalTheory_LeviCut_GridProof_keeps_range__pair_f60ad5ba9ceb
-- name    : P2M_GlobalTheory_LeviCut_GridProof_keeps_range__pair_f60ad5ba9ceb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:50:31.666258+00:00
-- url     : https://prove2.me/theorems/367294b3-8d22-5b2c-9f9d-3aa6a0dfe1b0
-- title:
--   P2 M Global Theory Levi Cut Grid Proof keeps range  pair f60ad5ba9ceb: P2 M Global Theory Levi Cut Grid Proof keeps range  pair f60ad5ba9ceb
-- statement:
--   The P2 M Global Theory Levi Cut Grid Proof keeps range  pair f60ad5ba9ceb construction uses the P2 M Global Theory Levi Cut Grid Proof keeps range  pair f60ad5ba9ceb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GridInvarianceOfRankOneTwo.lean#L161-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GridInvarianceOfRankOneTwo.lean#L161-L176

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

theorem P2M_GlobalTheory_LeviCut_GridProof_keeps_range__pair_f60ad5ba9ceb {P : W → Prop} (h : ℕ → Module.End ℚ W) (k : ℕ) (hpair : Keeps P (h k * h (k + 1))) :
    ∀ n s, s ≤ k → k + 1 < s + n → (∀ m, s ≤ m → m < s + n → m ≠ k → m ≠ k + 1 → Keeps P (h m)) →
      Keeps P ((List.range' s n).map h).prod := by sorry

alias «GlobalTheory».«LeviCut».«GridProof».«keeps_range'_pair» := P2M_GlobalTheory_LeviCut_GridProof_keeps_range__pair_f60ad5ba9ceb
