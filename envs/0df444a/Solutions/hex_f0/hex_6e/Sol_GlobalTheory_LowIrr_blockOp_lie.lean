-- Prove2me | solution 1 for GlobalTheory.LowIrr.blockOp_lie
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:42:52.168142+00:00
-- url     : https://prove2.me/submissions/b1ca52be-7ae3-4f4c-b868-30de76729b0e

import Mathlib
import Definitions.hex_b9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EabIsKCInr
import Definitions.hex_0f.hex_62.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsJointIntEigenvectorOfStable
import Definitions.hex_84.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsJointHighest
import Theorems.hex_b9.hex_e1.Thm_GlobalTheory_Capelli_rowOp_lie
import Theorems.hex_c1.hex_15.Thm_GlobalTheory_LowIrr_blockOp_diag
import Theorems.hex_1e.hex_20.Thm_GlobalTheory_LowIrr_zyW_inj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions.TH
open GlobalTheory GlobalTheory.LowIrr
theorem solution (P Q R S : ℕ) (i k l : Fin (R + S)) :
    blockOp P Q R S i i * blockOp P Q R S k l - blockOp P Q R S k l * blockOp P Q R S i i =
      ((if i = k then 1 else 0) - (if i = l then 1 else 0) : ℂ) • blockOp P Q R S k l := by
  rw [blockOp_diag]
  by_cases hkl : ((k : ℕ) < R ↔ (l : ℕ) < R)
  · have e : blockOp P Q R S k l = GlobalTheory.Capelli.rowOp ℂ (zyW P Q R S) k l := if_pos hkl
    rw [e, GlobalTheory.Capelli.rowOp_lie _ (zyW_inj P Q R S)]
    by_cases hik : i = k <;> by_cases hil : i = l
    · subst hik; subst hil; simp
    · subst hik; simp [hil, Ne.symm hil]
    · subst hil; simp [hik]
    · simp [hik, hil, Ne.symm hil]
  · have e : blockOp P Q R S k l = 0 := if_neg hkl
    rw [e]; simp
