-- Prove2me | solution 1 for FoundationsML.ModelSelection.srm_zero_empirical_error_truncation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T05:22:19.708104+00:00
-- url     : https://prove2.me/submissions/3fe10378-d43a-4e17-a187-182f0b944544

import Mathlib
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Definitions.hex_c7.hex_e5.Def_FoundationsML_ModelSelection_RademacherComplexity_v2
import Theorems.hex_0a.hex_a3.Thm_FoundationsML_ModelSelection_rademacher_complexity_mono_binary

open MeasureTheory

open FoundationsML.ModelSelection in
theorem solution {X : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → ℝ) (Hk : ℕ → Set (X → ℝ))
    (hHk : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, ∀ x, h x = 1 ∨ h x = -1)
    (hNested : ∀ k, 1 ≤ k → Hk k ⊆ Hk (k + 1)) (m : ℕ)
    (hHk_sup : ∀ k, 1 ≤ k →
      Measurable (fun S : Fin m → X => EmpiricalRademacherComplexity (Hk k) S))
    (S : Fin m → X) (k₀ : ℕ) (hk₀ : 1 ≤ k₀) (h₀ : X → ℝ) (hh₀ : h₀ ∈ Hk k₀)
    (hzero : EmpiricalError S c h₀ = 0) :
    ∀ k, k₀ ≤ k → ∀ h ∈ Hk k,
      EmpiricalError S c h₀ + RademacherComplexity D (Hk k₀) m + Real.sqrt (Real.log k₀ / m) ≤
        EmpiricalError S c h + RademacherComplexity D (Hk k) m + Real.sqrt (Real.log k / m) := by
  intro k hk h hh
  have hchain : ∀ a b : ℕ, 1 ≤ a → a ≤ b → Hk a ⊆ Hk b := by
    intro a b ha hab
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih => exact ih.trans (hNested n (le_trans ha hn))
  have hk1 : 1 ≤ k := le_trans hk₀ hk
  have hR := rademacher_complexity_mono_binary D m _ _ (hchain _ _ hk₀ hk)
    ⟨h₀, hh₀⟩ (hHk k hk1) (hHk_sup _ hk₀) (hHk_sup k hk1)
  have hS : Real.sqrt (Real.log k₀ / m) ≤ Real.sqrt (Real.log k / m) := by
    apply Real.sqrt_le_sqrt
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact Real.log_le_log (by exact_mod_cast hk₀) (by exact_mod_cast hk)
  have hE : 0 ≤ EmpiricalError S c h := by unfold EmpiricalError; positivity
  rw [hzero]
  linarith
