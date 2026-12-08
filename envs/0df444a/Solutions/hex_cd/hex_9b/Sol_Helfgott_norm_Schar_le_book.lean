-- Prove2me | solution 1 for Helfgott.norm_Schar_le_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-08T05:14:47.921256+00:00
-- url     : https://prove2.me/submissions/1704f823-8113-493c-98ee-d7bc9d25c26e

import Mathlib
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Definitions.hex_a9.hex_00.Def_Helfgott_LargeSieveFarc
open MeasureTheory Set Finset
open scoped BigOperators ENNReal
open Helfgott

namespace Helfgott

theorem aux_schar {q : ℕ} (ψ : DirichletCharacter ℂ q) (a : ℕ → ℂ) (β : ℝ)
    (ha : Summable fun n => ‖a n‖) :
    ‖Schar ψ a β‖ ≤ ∑' n, ‖a n‖ := by
  have hterm : ∀ n : ℕ, ‖a n * ψ (n : ZMod q) * Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * β))‖
      ≤ ‖a n‖ := by
    intro n
    have h1 : ‖ψ (n : ZMod q)‖ ≤ 1 := ψ.norm_le_one _
    have h2 : ‖Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * β))‖ = 1 := by
      rw [Complex.norm_exp]
      simp
    rw [norm_mul, norm_mul, h2, mul_one]
    calc ‖a n‖ * ‖ψ (n : ZMod q)‖ ≤ ‖a n‖ * 1 :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = ‖a n‖ := by ring
  have hS : Summable fun n : ℕ =>
      a n * ψ (n : ZMod q) * Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * β)) :=
    Summable.of_norm_bounded ha hterm
  have hn : Summable fun n : ℕ =>
      ‖a n * ψ (n : ZMod q) * Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * β))‖ := hS.norm
  calc ‖Schar ψ a β‖
      ≤ ∑' n : ℕ, ‖a n * ψ (n : ZMod q) * Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * β))‖ :=
        norm_tsum_le_tsum_norm hn
    _ ≤ ∑' n : ℕ, ‖a n‖ := hn.tsum_le_tsum hterm ha



end Helfgott

theorem solution {q : ℕ} (ψ : DirichletCharacter ℂ q) (a : ℕ → ℂ) (β : ℝ)
    (ha : Summable fun n => ‖a n‖) :
    ‖Schar ψ a β‖ ≤ ∑' n, ‖a n‖ :=
  Helfgott.aux_schar ψ a β ha
