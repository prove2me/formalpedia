-- Prove2me | solution 1 for GlobalTheory.LeviCut.hw_first
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T20:19:41.671624+00:00
-- url     : https://prove2.me/submissions/1b27f9b2-c9b8-4a96-b2c5-c85edc653432

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_bf.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylHighestWeightRestrictionBlockDiagonal
import Theorems.hex_64.hex_08.Thm_GlobalTheory_LeviCut_nuNext_natAdd
import Theorems.hex_24.hex_60.Thm_GlobalTheory_LeviCut_nuNext_castAdd
import Theorems.hex_60.hex_cc.Thm_GlobalTheory_LeviCut_sum_sub_nuNext
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LeviCut
namespace GlobalTheory.LeviCut
theorem _root_.solution (p q : ℕ) (ν : Fin (p + q) → ℕ) (hν : Antitone ν) :
    (∏ i : Fin p, lpMinor ℚ ((i : ℕ) + 1) (by omega) (by omega) ^
        (ν (Fin.castAdd q i) - nuNext ν (Fin.castAdd q i))) *
      lpMinor ℚ p le_rfl le_rfl ^ (∑ j : Fin q, (ν (Fin.natAdd p j) - nuNext ν (Fin.natAdd p j))) =
      hw ℚ le_rfl (fun i => ν (Fin.castAdd q i)) := by
  rcases p with _ | p
  · simp [hw, lpMinor, Matrix.det_isEmpty]
  · rw [hw, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, mul_assoc]
    simp only [Fin.val_last]
    rw [← pow_add]
    congr 1
    · refine Finset.prod_congr rfl fun k _ => ?_
      rw [nuNext_castAdd (p + 1) q ν k.castSucc (by simp)]
    · have hl : nuNext (fun i => ν (Fin.castAdd q i)) (Fin.last p) = 0 := by
        unfold nuNext; rw [dif_neg (by simp)]
      rw [hl, Nat.sub_zero]
      congr 1
      simp_rw [nuNext_natAdd]
      rcases q with _ | q
      · simp [nuNext]
      · rw [sum_sub_nuNext q (fun j => ν (Fin.natAdd (p + 1) j))
          (fun a b hab => hν (by rw [Fin.le_def] at hab ⊢; simp only [Fin.val_natAdd]; omega))]
        have h0 : nuNext ν (Fin.castAdd (q + 1) (Fin.last p)) = ν (Fin.natAdd (p + 1) 0) := by
          unfold nuNext; rw [dif_pos (by simp <;> omega)]; congr 1
        have := hν (show Fin.castAdd (q + 1) (Fin.last p) ≤ Fin.natAdd (p + 1) 0 by
          simp [Fin.le_def])
        rw [h0]
        omega
end GlobalTheory.LeviCut
