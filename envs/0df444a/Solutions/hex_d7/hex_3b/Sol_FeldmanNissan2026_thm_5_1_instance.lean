-- Prove2me | solution 1 for FeldmanNissan2026.thm_5_1_instance
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T03:56:27.697877+00:00
-- url     : https://prove2.me/submissions/993e95c2-6c20-4ef3-be43-f83435539b1f

import Definitions.hex_b1.hex_bd.Def_FeldmanNissan2026_Defs
import Mathlib

namespace FNAux

/-- The instance of Theorem 5.1 with natural-number values. -/
def wId : Fin 3 → Fin 15 → ℕ :=
  ![![48548, 48001, 48000, 12084, 12001, 12000, 3116, 3001, 3000, 572, 532, 152, 88, 80, 8],
    ![48532, 48001, 48000, 12004, 12001, 12000, 3004, 3001, 3000, 636, 560, 140, 60, 32, 8],
    ![48536, 48001, 48000, 12080, 12001, 12000, 3112, 3001, 3000, 540, 532, 160, 52, 44, 8]]

theorem vId_eq (i : Fin 3) (g : Fin 15) :
    FeldmanNissan2026.vIdentical i g = (wId i g : ℝ) := by
  fin_cases i <;> fin_cases g <;> simp [FeldmanNissan2026.vIdentical, wId]

theorem wId_pos : ∀ i g, 0 < wId i g := by decide

theorem wId_strict : ∀ i (k : Fin 14), wId i k.succ < wId i k.castSucc := by decide

end FNAux

open FeldmanNissan2026

theorem solution :
    (∀ i g, 0 < vIdentical i g) ∧ (∀ i g, ∃ k : ℕ, vIdentical i g = k) ∧
      CommonStrictRanking vIdentical := by
  refine ⟨?_, ?_, ?_⟩
  · intro i g
    rw [FNAux.vId_eq]
    exact_mod_cast FNAux.wId_pos i g
  · intro i g
    exact ⟨FNAux.wId i g, FNAux.vId_eq i g⟩
  · refine ⟨Equiv.refl _, ?_⟩
    intro i
    rw [Fin.strictAnti_iff_succ_lt]
    intro k
    simp only [Equiv.refl_apply]
    rw [FNAux.vId_eq, FNAux.vId_eq]
    exact_mod_cast FNAux.wId_strict i k
