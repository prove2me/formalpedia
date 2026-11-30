-- Prove2me | solution 1 for PI.SmithWork.smith
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:46:14.095261+00:00
-- url     : https://prove2.me/submissions/7395d0f4-97c3-45f7-ab5c-ddafd8556840

import Mathlib
import Definitions.hex_54.hex_82.Def_Formalism_PeriodIntegrals_SmithMat
import Definitions.hex_0a.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SmithNormalForm_IsUnitOneAddVecMulVec
import Definitions.hex_d9.hex_50.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SmithNormalForm_ExistsMoveRow
import Theorems.hex_ca.hex_9a.Thm_PI_SmithWork_exists_blk
import Theorems.hex_29.hex_5e.Thm_PI_SmithWork_Eqv_blk
import Theorems.hex_62.hex_76.Thm_PI_SmithWork_Eqv_mul_left
import Theorems.hex_aa.hex_10.Thm_PI_SmithWork_Eqv_mul_right
import Theorems.hex_58.hex_23.Thm_PI_SmithWork_Eqv_refl
import Theorems.hex_1e.hex_2f.Thm_PI_SmithWork_Eqv_trans
import Theorems.hex_81.hex_a8.Thm_PI_SmithWork_blk_succ_succ
import Theorems.hex_2d.hex_c0.Thm_PI_SmithWork_blk_succ_zero
import Theorems.hex_6c.hex_6a.Thm_PI_SmithWork_blk_zero_succ
import Theorems.hex_8d.hex_8c.Thm_PI_SmithWork_blk_zero_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PI.SmithWork.blk_succ_succ
attribute [local simp] PI.SmithWork.blk_succ_zero
attribute [local simp] PI.SmithWork.blk_zero_succ
attribute [local simp] PI.SmithWork.blk_zero_zero



set_option autoImplicit false
open PI PI.SmithWork
open Matrix
variable {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
namespace PI.SmithWork
theorem _root_.solution (n : ℕ) : ∀ A : Matrix (Fin n) (Fin n) R,
    ∃ d : Fin n → R, Eqv A (diagonal d) ∧ ∀ i j, i ≤ j → d i ∣ d j := by
  induction n with
  | zero =>
    intro A
    refine ⟨fun i => i.elim0, ?_, fun i => i.elim0⟩
    have e : A = diagonal (fun i : Fin 0 => i.elim0) := by
      ext i
      exact i.elim0
    rw [← e]
    exact Eqv.refl A
  | succ n ih =>
    intro A
    obtain ⟨b, D, hAD, hbD⟩ := exists_blk A
    obtain ⟨d, hD, hd⟩ := ih D
    obtain ⟨U, V, hU, hV, hUV⟩ := hD
    have hbd : ∀ i, b ∣ d i := by
      intro i
      have h := congrFun (congrFun hUV i) i
      rw [Matrix.diagonal_apply_eq] at h
      rw [← h, Matrix.mul_apply]
      refine Finset.dvd_sum fun l _ => ?_
      rw [Matrix.mul_apply, Finset.sum_mul]
      refine Finset.dvd_sum fun m _ => ?_
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (hbD m l) _) _
    have eb : blk b (diagonal d) = diagonal (Fin.cons b d : Fin (n + 1) → R) := by
      ext a c
      cases a using Fin.cases with
      | zero =>
        cases c using Fin.cases with
        | zero => simp
        | succ k => simp [Matrix.diagonal_apply, (Fin.succ_ne_zero k).symm]
      | succ i =>
        cases c using Fin.cases with
        | zero => simp [Matrix.diagonal_apply, Fin.succ_ne_zero]
        | succ k => simp [Matrix.diagonal_apply, Fin.succ_inj]
    refine ⟨Fin.cons b d, ?_, ?_⟩
    · rw [← eb]
      exact hAD.trans (Eqv.blk ⟨U, V, hU, hV, hUV⟩ b)
    · intro i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact dvd_refl _
        | succ j' => simpa using hbd j'
      | succ i' =>
        cases j using Fin.cases with
        | zero => exact absurd hij (by simp [Fin.succ_ne_zero])
        | succ j' => simpa using hd i' j' (Fin.succ_le_succ_iff.mp hij)
end PI.SmithWork
