-- Prove2me | solution 1 for QCloneFan.eq_168
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T11:34:37.2272+00:00
-- url     : https://prove2.me/submissions/c7227b4f-436f-444a-a455-ebf5798acb7a

import Mathlib
import Definitions.hex_2e.hex_0e.Def_QCloneFan_Basic

noncomputable section

open QCloneFan Matrix MeasureTheory
open scoped ComplexConjugate Kronecker ComplexOrder

private theorem equator_projector (φ : ℝ) :
    ketbra (equator φ) (equator φ) = (1 / 2 : ℂ) •
      (1 + (Real.cos φ : ℂ) • pauliX + (Real.sin φ : ℂ) • pauliY) := by
  have h : (Real.sqrt 2 : ℂ) * Real.sqrt 2 = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num), Complex.ofReal_ofNat]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [ketbra, equator, pauliX, pauliY, -one_div, div_mul_div_comm, h,
      Complex.mul_conj', Complex.norm_exp_ofReal_mul_I]
  all_goals
    simp only [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring

theorem solution (T : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) (η : ℝ)
    (hT : ∀ φ ∈ ({0, Real.pi, Real.pi / 2, 3 * Real.pi / 2} : Set ℝ),
      T (ketbra (equator φ) (equator φ)) = (η : ℂ) • ketbra (equator φ) (equator φ) +
        (((1 - η) / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :
    T 1 = 1 ∧
    ∀ φ : ℝ, T (ketbra (equator φ) (equator φ)) = (η : ℂ) • ketbra (equator φ) (equator φ) +
        (((1 - η) / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hx := hT 0 (by simp)
  have hn := hT Real.pi (by simp)
  have hy := hT (Real.pi / 2) (by simp)
  simp [equator_projector, map_smul] at hx hn hy
  -- Adding and subtracting the two x equations isolates I and X.
  have h1 : T 1 = 1 := by
    linear_combination (norm := module) hx + hn
  have hX : T pauliX = (η : ℂ) • pauliX := by
    linear_combination (norm := module) hx - hn
  have hY : T pauliY = (η : ℂ) • pauliY := by
    linear_combination (norm := module) (2 : ℂ) • hy - h1
  refine ⟨h1, fun φ => ?_⟩
  simp only [equator_projector, map_smul, map_add, h1, hX, hY]
  push_cast
  module
