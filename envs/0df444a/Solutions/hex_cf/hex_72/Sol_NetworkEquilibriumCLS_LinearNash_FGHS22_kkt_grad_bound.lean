-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.FGHS22.kkt_grad_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:47:43.910962+00:00
-- url     : https://prove2.me/submissions/23a084dc-6915-4f88-a5f3-28cf3c88876e

import Mathlib
import Definitions.hex_72.hex_19.Def_NetworkEquilibriumCLS_LinearNash_KKT2DPromise

open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.FGHS22

theorem solution (C : KKTInstance) (hC : C.Valid) (x : Fin 2 → ℝ) (hx : InCube x)
    (i : Fin 2) : |kktGrad C x i| ≤ 2 * C.lipschitz := by
  obtain ⟨-, hL, -, -, hlip⟩ := hC
  have hL' : (0 : ℝ) ≤ C.lipschitz := by exact_mod_cast hL.le
  obtain ⟨s, hs, hy⟩ : ∃ s : ℝ, |s| = 1 / 2 ∧ 0 ≤ x i + s ∧ x i + s ≤ 1 := by
    obtain ⟨h0, h1⟩ := hx i
    by_cases h : x i ≤ 1 / 2
    · exact ⟨1 / 2, by norm_num, by linarith, by linarith⟩
    · exact ⟨-(1 / 2), by norm_num, by linarith, by linarith⟩
  set y := Function.update x i (x i + s) with hydef
  have hyc : InCube y := by
    intro j
    by_cases hj : j = i
    · subst hj; simp [hydef]; exact hy
    · simp [hydef, Function.update_of_ne hj]; exact hx j
  obtain ⟨h1, -, h3⟩ := hlip x y hx hyc
  have hdiff : ∀ j, y j - x j = if j = i then s else 0 := by
    intro j; by_cases hj : j = i
    · subst hj; simp [hydef]
    · simp [hydef, hj]
  have hn : norm2 (x - y) = 1 / 2 ∧ norm2 (y - x) = 1 / 2 := by
    have hsq : s ^ 2 = 1 / 4 := by
      rcases abs_eq (by norm_num : (0:ℝ) ≤ 1/2) |>.mp hs with h | h <;> rw [h] <;> norm_num
    have e : ∀ j, (x - y) j ^ 2 = (if j = i then 1 / 4 else 0) ∧ (y - x) j ^ 2 = (if j = i then 1 / 4 else 0) := by
      intro j
      simp only [Pi.sub_apply]
      have := hdiff j
      constructor
      · rw [show x j - y j = -(y j - x j) by ring, this]; split_ifs <;> simp [hsq]
      · rw [this]; split_ifs <;> simp [hsq]
    have hsum : ∀ v : Fin 2 → ℝ, (∀ j, v j ^ 2 = if j = i then 1 / 4 else 0) → norm2 v = 1 / 2 := by
      intro v hv
      unfold norm2
      rw [hv 0, hv 1]
      rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      congr 1
      fin_cases i <;> simp
    exact ⟨hsum _ (fun j => (e j).1), hsum _ (fun j => (e j).2)⟩
  rw [hn.1] at h1
  rw [hn.2] at h3
  have hsum : ∑ j, kktGrad C x j * (y j - x j) = kktGrad C x i * s := by
    rw [Finset.sum_eq_single i]
    · rw [hdiff i, if_pos rfl]
    · intro j _ hj; rw [hdiff j, if_neg hj, mul_zero]
    · simp
  rw [hsum] at h3
  have hfx : |kktF C y - kktF C x| ≤ C.lipschitz * (1 / 2) := by rw [abs_sub_comm]; exact h1
  have key : |kktGrad C x i * s| ≤ C.lipschitz * (1 / 2) + C.lipschitz / 2 * (1 / 2) ^ 2 := by
    calc |kktGrad C x i * s| = |(kktF C y - kktF C x) - (kktF C y - kktF C x - kktGrad C x i * s)| := by ring_nf
      _ ≤ |kktF C y - kktF C x| + |kktF C y - kktF C x - kktGrad C x i * s| := abs_sub _ _
      _ ≤ _ := add_le_add hfx h3
  rw [abs_mul, hs] at key
  nlinarith [abs_nonneg (kktGrad C x i)]
