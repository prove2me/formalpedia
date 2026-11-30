-- Prove2me | solution 1 for FoundationsML.MultiClass.ecoc_decoding_figure2_example
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:41:43.331562+00:00
-- url     : https://prove2.me/submissions/5135b8b5-3134-4faf-a536-8620a24b1208

import Mathlib

theorem solution :
    let M : Fin 4 → Fin 7 → ℝ := ![![-1, 0, -1, -1, 1, -1, -1], ![1, -1, 0, 1, 1, 1, -1],
      ![1, 0, -1, -1, -1, 1, 1], ![-1, -1, 1, 0, -1, -1, 1]]
    let f : Fin 7 → ℝ := ![1 / 2, -7, -1, -2, -10, -12, 9]
    let dH : Fin 4 → ℝ := fun r => ∑ s, (1 - Real.sign (M r s * f s)) / 2
    let dL : Fin 4 → ℝ := fun r => ∑ s, Real.exp (-(M r s * f s))
    (dH 0 = 7 / 2 ∧ dH 1 = 9 / 2 ∧ dH 2 = 3 / 2 ∧ dH 3 = 5 / 2) ∧
      (∀ r, r ≠ 2 → dH 2 < dH r) ∧ (∀ r, r ≠ 3 → dL 3 < dL r) := by
  intro M f dH dL
  have hpos : ∀ x : ℝ, 0 < x → Real.sign x = 1 := fun x hx => Real.sign_of_pos hx
  have hneg : ∀ x : ℝ, x < 0 → Real.sign x = -1 := fun x hx => Real.sign_of_neg hx
  have h0 : dH 0 = 7 / 2 := by
    simp [dH, M, f, Fin.sum_univ_seven]
    norm_num [Real.sign_of_pos, Real.sign_of_neg]
  have h1 : dH 1 = 9 / 2 := by
    simp [dH, M, f, Fin.sum_univ_seven]
    norm_num [Real.sign_of_pos, Real.sign_of_neg]
  have h2 : dH 2 = 3 / 2 := by
    simp [dH, M, f, Fin.sum_univ_seven]
    norm_num [Real.sign_of_pos, Real.sign_of_neg]
  have h3 : dH 3 = 5 / 2 := by
    simp [dH, M, f, Fin.sum_univ_seven]
    norm_num [Real.sign_of_pos, Real.sign_of_neg]
  refine ⟨⟨h0, h1, h2, h3⟩, ?_, ?_⟩
  · intro r hr
    fin_cases r
    · simp only [Fin.zero_eta, Fin.isValue]; rw [h2, h0]; norm_num
    · simp only [Fin.mk_one, Fin.isValue]; rw [h2, h1]; norm_num
    · exact absurd rfl hr
    · simp only [Fin.reduceFinMk, Fin.isValue]; rw [h2, h3]; norm_num
  · -- loss-based decoding
    have hexp_le : ∀ k : ℝ, 0 ≤ k → Real.exp (-k) ≤ 1 / (1 + k) := by
      intro k hk
      rw [Real.exp_neg, ← one_div]
      apply one_div_le_one_div_of_le (by linarith)
      have := Real.add_one_le_exp k; linarith
    have he1 : Real.exp 1 < 2.72 := by have := Real.exp_one_lt_d9; linarith
    have hehalf : Real.exp (1 / 2) < 2.72 := by
      have := Real.exp_le_exp.2 (show (1:ℝ) / 2 ≤ 1 by norm_num); linarith
    have hd3 : dL 3 < 7 := by
      simp [dL, M, f, Fin.sum_univ_seven]
      norm_num
      have a7 := hexp_le 7 (by norm_num)
      have a10 := hexp_le 10 (by norm_num)
      have a12 := hexp_le 12 (by norm_num)
      have a9 := hexp_le 9 (by norm_num)
      norm_num at a7 a10 a12 a9
      linarith
    have hbig : ∀ k : ℝ, 9 ≤ k → 10 ≤ Real.exp k := by
      intro k hk; have := Real.add_one_le_exp k; linarith
    have hnn : ∀ x : ℝ, 0 ≤ Real.exp x := fun x => (Real.exp_pos x).le
    intro r hr
    refine lt_of_lt_of_le hd3 ?_
    fin_cases r
    · simp [dL, M, f, Fin.sum_univ_seven]
      norm_num
      have := hbig 10 (by norm_num)
      linarith [Real.exp_pos (1/2), Real.exp_pos (-1/2), Real.exp_pos (1), Real.exp_pos (-1), Real.exp_pos (2), Real.exp_pos (-2), Real.exp_pos (7), Real.exp_pos (-7), Real.exp_pos (9), Real.exp_pos (-9), Real.exp_pos (10), Real.exp_pos (-10), Real.exp_pos (12), Real.exp_pos (-12)]
    · simp [dL, M, f, Fin.sum_univ_seven]
      norm_num
      have := hbig 10 (by norm_num)
      linarith [Real.exp_pos (1/2), Real.exp_pos (-1/2), Real.exp_pos (1), Real.exp_pos (-1), Real.exp_pos (2), Real.exp_pos (-2), Real.exp_pos (7), Real.exp_pos (-7), Real.exp_pos (9), Real.exp_pos (-9), Real.exp_pos (10), Real.exp_pos (-10), Real.exp_pos (12), Real.exp_pos (-12)]
    · simp [dL, M, f, Fin.sum_univ_seven]
      norm_num
      have := hbig 12 (by norm_num)
      linarith [Real.exp_pos (1/2), Real.exp_pos (-1/2), Real.exp_pos (1), Real.exp_pos (-1), Real.exp_pos (2), Real.exp_pos (-2), Real.exp_pos (7), Real.exp_pos (-7), Real.exp_pos (9), Real.exp_pos (-9), Real.exp_pos (10), Real.exp_pos (-10), Real.exp_pos (12), Real.exp_pos (-12)]
    · exact absurd rfl hr
