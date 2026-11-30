-- Prove2me | solution 1 for GlobalTheory.CholFrame.gradedGram_chol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:22:51.535135+00:00
-- url     : https://prove2.me/submissions/f5ce4ddb-daf0-4d43-a8df-3a74030396ea

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_88.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineGramCurvatureFormula
import Theorems.hex_62.hex_eb.Thm_GlobalTheory_CholFrame_det_firstGram_chol
import Theorems.hex_a9.hex_c9.Thm_GlobalTheory_HermFrame_det_firstGram_succ
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero



set_option autoImplicit false
open Matrix Complex ComplexConjugate Filter Topology GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CholFrame
namespace GlobalTheory.CholFrame
theorem _root_.solution {N : ℕ} (S : Matrix (Fin N) (Fin N) ℂ) (hS : S.BlockTriangular id)
    (hd : ∀ j, S j j ≠ 0) (i : Fin N) :
    gradedGram (Sᵀ * Sᴴᵀ) i () () = S i i * conj (S i i) := by
  have hne : ∀ j, S j j * conj (S j j) ≠ 0 := fun j => mul_ne_zero (hd j) (by simpa using hd j)
  have h0 : (firstGram i.2.le (Sᵀ * Sᴴᵀ)).det ≠ 0 := by
    rw [det_firstGram_chol _ S hS]; exact Finset.prod_ne_zero_iff.2 fun m _ => hne _
  have h := det_firstGram_succ (Sᵀ * Sᴴᵀ) i (Ne.isUnit h0)
  rw [det_firstGram_chol _ S hS, det_firstGram_chol _ S hS, Fin.prod_univ_castSucc] at h
  have hl : Fin.castLE i.2 (Fin.last i) = i := Fin.ext rfl
  rw [hl] at h
  have h0' : ∏ m : Fin i, S (Fin.castLE i.2.le m) (Fin.castLE i.2.le m) *
      conj (S (Fin.castLE i.2.le m) (Fin.castLE i.2.le m)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun m _ => hne _
  exact (mul_left_cancel₀ h0' h.symm)
end GlobalTheory.CholFrame
