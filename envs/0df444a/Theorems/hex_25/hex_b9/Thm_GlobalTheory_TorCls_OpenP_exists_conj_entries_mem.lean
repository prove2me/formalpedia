-- Prove2me | Theorems.hex_25.hex_b9.Thm_GlobalTheory_TorCls_OpenP_exists_conj_entries_mem
-- name    : GlobalTheory.TorCls.OpenP.exists_conj_entries_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:25:21.08702+00:00
-- url     : https://prove2.me/theorems/25b94c80-c7de-593f-bb07-adea386e15f1
-- title:
--   Open P: exists conj entries mem
-- statement:
--   The Open P construction uses the exists conj entries mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusExtensionModuleStructure.lean#L114-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusExtensionModuleStructure.lean#L114-L157

import Mathlib
import Definitions.hex_2b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormGroupToPadicPointsDegreeOneEqUnitaryPoints
import Definitions.hex_74.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExtensionModuleStructure
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx GlobalTheory.TorCls
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.TorCls GlobalTheory.TorCls.OpenP
variable (p : ℕ) [Fact p.Prime]

theorem GlobalTheory.TorCls.OpenP.exists_conj_entries_mem (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (r : ℕ) {n : ℕ}
    (R : GL (Fin n) (KQ p K r)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ M : Matrix (Fin n) (Fin n) K,
      (∀ i j, ‖(((M - 1) i j : K) : PadicAlgCl p)‖ < ε) →
      ∀ i l, (((R⁻¹ : GL (Fin n) (KQ p K r)) : Matrix (Fin n) (Fin n) (KQ p K r)) * M.map (inclK p K r) *
        (R : Matrix (Fin n) (Fin n) (KQ p K r))) i l ∈ intKQ p K r := by sorry
