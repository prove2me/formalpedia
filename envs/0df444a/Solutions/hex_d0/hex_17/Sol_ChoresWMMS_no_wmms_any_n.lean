-- Prove2me | solution 1 for ChoresWMMS.no_wmms_any_n
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T21:11:37.734367+00:00
-- url     : https://prove2.me/submissions/2e8fbd86-fbf9-45e9-b2fa-c06aafd14ed1

import Theorems.hex_e3.hex_a4.Thm_ChoresWMMS_theorem_5
import Theorems.hex_e9.hex_bf.Thm_ChoresWMMS_theorem_5_ratio_monotone

open ChoresWMMS Finset

theorem solution (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    ∃ (m : ℕ) (I : ChoresWMMS.Instance (Fin n) (Fin m)),
      I.Valid ∧ I.Normalized ∧ Antitone I.w ∧
      NoAllocationBetterThan I ((Real.sqrt 3 + 1) / 2) ∧
      ∀ A : Fin m → Fin n, ¬ IsApproxWMMS I 1 A := by
  set f : ℕ → ℝ := fun n => ((n : ℝ) + Real.sqrt (5 * (n : ℝ) ^ 2 - 4 * n)) / (2 * n) with hf
  obtain ⟨-, hmono, -⟩ := theorem_5_ratio_monotone
  have hle : ∀ j, 2 ≤ j → f 2 ≤ f j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      have := hmono j (by omega)
      exact le_trans ih (le_of_lt (by simpa [hf] using this))
  have hf2 : f 2 = (Real.sqrt 3 + 1) / 2 := by
    have h12 : Real.sqrt 12 = 2 * Real.sqrt 3 := by
      rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    simp only [hf]
    norm_num
    rw [h12]; ring
  obtain ⟨m, I, hV, hN, hA, hNo⟩ := theorem_5 n hn
  have hρ : (Real.sqrt 3 + 1) / 2 ≤ f n := hf2 ▸ hle n hn
  have hNo' : NoAllocationBetterThan I ((Real.sqrt 3 + 1) / 2) := by
    intro A β hβ
    exact hNo A β (lt_of_lt_of_le hβ (by simpa [hf] using hρ))
  refine ⟨m, I, hV, hN, hA, hNo', fun A => hNo' A 1 ?_⟩
  have : (1 : ℝ) < Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith
