-- Prove2me | solution 1 for GRH.dirichlet_zero_free_of_prime_ramp_upper_windows
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T02:05:52.760652+00:00
-- url     : https://prove2.me/submissions/dd97c2f0-89b6-4246-9ae8-31312fbd5a41

import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Theorems.hex_58.hex_84.Thm_Deduction_zeroFree_of_rpow_window

/- ASSEMBLY CANDIDATE ONLY: the exact singleton-family reduction was checked
locally; the live imported platform dependency module was not recompiled here. -/

set_option autoImplicit false

open scoped ArithmeticFunction.vonMangoldt
open Complex
noncomputable section

namespace RampBridgeCheck
open Deduction

/-- Exact prime-ramp target, reduced to the live general family theorem. -/
theorem singletonFamilyZeroFree
    (Hwindow : ∀ (F : CharFamily) {θ δ C : ℝ}, 0 < θ → θ < 1 → 0 < δ →
      (∀ Y₀ : ℝ, ∃ Y : ℝ, Y₀ ≤ Y ∧ ∀ y ∈ Set.Icc Y (Y ^ (1 + δ)),
        Gm F y ≤ C * y ^ θ) → ZeroFree F θ)
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (hχ : N = 1 ∨ χ ≠ 1) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1)
    (hwindows : ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧
      ∀ X : ℝ, 1 ≤ X → ∃ Y : ℝ, X ≤ Y ∧
        ∀ y ∈ Set.Icc Y (Y ^ (1 + δ)),
          (if N = 1 then
            (∑ n ∈ Finset.range (⌊y⌋₊ + 1),
              ArithmeticFunction.vonMangoldt n * max (y / (n : ℝ) - 1) 0) -
                y * (Real.log y - 1 - Real.eulerMascheroniConstant)
          else
            (∑ n ∈ Finset.range (⌊y⌋₊ + 1),
              ArithmeticFunction.vonMangoldt n * (χ (n : ZMod N)).re *
                max (y / (n : ℝ) - 1) 0) +
                  y * (deriv χ.LFunction 1 / χ.LFunction 1).re) ≤ C * y ^ θ) :
    ∀ s : ℂ, θ < s.re → s.re < 1 → χ.LFunction s ≠ 0 := by
  obtain ⟨δ, C, hδ, hC, hw⟩ := hwindows
  let F : CharFamily :=
    { ι := Unit
      N := fun _ => N
      χ := fun _ => χ
      a := fun _ => 1
      a_pos := fun _ => zero_lt_one
      adm := fun _ => hχ }
  have hgm (y : ℝ) : Gm F y =
      (if N = 1 then
        (∑ n ∈ Finset.range (⌊y⌋₊ + 1),
          ArithmeticFunction.vonMangoldt n * max (y / (n : ℝ) - 1) 0) -
            y * (Real.log y - 1 - Real.eulerMascheroniConstant)
      else
        (∑ n ∈ Finset.range (⌊y⌋₊ + 1),
          ArithmeticFunction.vonMangoldt n * (χ (n : ZMod N)).re *
            max (y / (n : ℝ) - 1) 0) +
              y * (deriv χ.LFunction 1 / χ.LFunction 1).re) := by
    by_cases hN : N = 1
    · subst N
      have hχ1 : χ = 1 := Subsingleton.elim _ _
      subst χ
      have hone (n : ℕ) : ((1 : DirichletCharacter ℂ 1) (n : ZMod 1)).re = 1 := by
        rw [MulChar.one_apply (isUnit_of_subsingleton _)]
        exact Complex.one_re
      simp [F, Gm, Gchi, ramp, hone]
      ring
    · have hχ1 : χ ≠ 1 := hχ.resolve_left hN
      simp [F, Gm, Gchi, ramp, hN, hχ1]
  have hZ : ZeroFree F θ := Hwindow F hθ hθ1 hδ (by
    intro Y₀
    obtain ⟨Y, hY, hbound⟩ := hw (max 1 Y₀) (le_max_left _ _)
    refine ⟨Y, (le_max_right _ _).trans hY, fun y hy => ?_⟩
    rw [hgm y]
    exact hbound y hy)
  intro s hs _
  exact hZ Unit.unit s hs

#print axioms singletonFamilyZeroFree

end RampBridgeCheck

/-- Exact target type for `eabeaaa2-3c8c-4f76-a62b-d3512cab57b7`. -/
theorem solution
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (hχ : N = 1 ∨ χ ≠ 1) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1)
    (hwindows : ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧
      ∀ X : ℝ, 1 ≤ X → ∃ Y : ℝ, X ≤ Y ∧
        ∀ y ∈ Set.Icc Y (Y ^ (1 + δ)),
          (if N = 1 then
            (∑ n ∈ Finset.range (⌊y⌋₊ + 1),
              ArithmeticFunction.vonMangoldt n * max (y / (n : ℝ) - 1) 0) -
                y * (Real.log y - 1 - Real.eulerMascheroniConstant)
          else
            (∑ n ∈ Finset.range (⌊y⌋₊ + 1),
              ArithmeticFunction.vonMangoldt n * (χ (n : ZMod N)).re *
                max (y / (n : ℝ) - 1) 0) +
                  y * (deriv χ.LFunction 1 / χ.LFunction 1).re) ≤ C * y ^ θ) :
    ∀ s : ℂ, θ < s.re → s.re < 1 → χ.LFunction s ≠ 0 := by
  exact RampBridgeCheck.singletonFamilyZeroFree
    Deduction.zeroFree_of_rpow_window χ hχ hθ hθ1 hwindows
