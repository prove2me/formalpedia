-- Prove2me | solution 1 for FullHolant.Supplement.proposition_F_A_1_line_facts
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:28:02.038377+00:00
-- url     : https://prove2.me/submissions/6dfdccf1-92a5-48aa-89dd-010a53ed45fb

import Mathlib

theorem solution {M : Type} [AddCommGroup M] [Module ℂ M]
    (V : Fin 4 → ZMod 3 → M) (ζ : ℂ) (hζ : 1 + ζ + ζ ^ 2 = 0) (A B : M) :
    (∀ (p q u : Fin 4) (r t v : ZMod 3),
        (V p r - V q t) - (V p r - V u v) + (V q t - V u v) = 0) ∧
    (ζ • (A - B) + ζ ^ 2 • (A - ζ • B) + (A - ζ ^ 2 • B) = 0) ∧
    (∀ A' B' : M, A' - B' = A - B → A' - ζ • B' = A - ζ • B → A' = A ∧ B' = B) ∧
    Function.Bijective (fun x : ZMod 3 × ZMod 3 => (x.1 + x.2, x.1 - x.2)) ∧
    4 * 3 + 6 * 3 ^ 2 = 66 ∧
    4 + 6 * 2 * 3 + 6 * 3 ^ 2 + Nat.choose 4 3 * 3 ^ 3 = 202 ∧ 202 * 6 = 1212 ∧
    Matrix.det !![(1 : ℤ), 1, 1, 1; 1, 1, -1, -1; 1, -1, 1, -1; 1, -1, -1, 1] = -16 ∧
    ((-16 : ℤ) : ZMod 3) ≠ 0 ∧
    1 * 2 ^ (6 - 1) + Nat.choose 6 2 * 2 ^ (6 - 2)
      + (Nat.choose 6 2 * Nat.choose 4 2 / Nat.factorial 3) * 2 ^ (6 - 3) = 392 ∧
    1 + 392 + 480 = 873 := by
  have hζ1 : ζ - 1 ≠ 0 := by
    intro h
    have : ζ = 1 := by linear_combination h
    rw [this] at hζ; norm_num at hζ
  refine ⟨?_, ?_, ?_, ?_, by norm_num, by decide, by norm_num, ?_, by decide, by decide, by norm_num⟩
  · intro p q u r t v; abel
  · have hζ3 : ζ ^ 3 = 1 := by linear_combination (ζ - 1) * hζ
    have e : ζ • (A - B) + ζ ^ 2 • (A - ζ • B) + (A - ζ ^ 2 • B)
        = (1 + ζ + ζ ^ 2) • A - (ζ + ζ ^ 3 + ζ ^ 2) • B := by module
    rw [e, hζ3, show ζ + 1 + ζ ^ 2 = 1 + ζ + ζ ^ 2 by ring, hζ, zero_smul, zero_smul, sub_zero]
  · intro A' B' h1 h2
    have hB : (ζ - 1) • B' = (ζ - 1) • B := by
      have : (A' - B') - (A' - ζ • B') = (A - B) - (A - ζ • B) := by rw [h1, h2]
      rw [sub_smul, sub_smul, one_smul, one_smul]
      calc ζ • B' - B' = (A' - B') - (A' - ζ • B') := by abel
        _ = (A - B) - (A - ζ • B) := this
        _ = ζ • B - B := by abel
    have hBB : B' = B := smul_right_injective M hζ1 hB
    refine ⟨?_, hBB⟩
    rw [hBB] at h1
    simpa using h1
  · rw [← Finite.injective_iff_bijective]
    decide
  · rw [Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove, Matrix.submatrix]
