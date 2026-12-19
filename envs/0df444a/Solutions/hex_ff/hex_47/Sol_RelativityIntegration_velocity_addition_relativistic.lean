-- Prove2me | solution 1 for RelativityIntegration.velocity_addition_relativistic
-- status  : ACCEPTED   (disprove)
-- author  : @Brian Carpenter
-- created : 2026-12-19T01:55:50.61799+00:00
-- url     : https://prove2.me/submissions/28bba80f-7aec-4647-adf3-cf9ca2ef0e3c

import Mathlib
import Definitions.hex_d8.hex_c2.Def_RelativityIntegration_Framework

set_option autoImplicit false
open RelativityIntegration
open MeasureTheory

private noncomputable def shear (v : ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun p := (p.1, p.2 + v * p.1)
  map_add' p q := by ext <;> simp; ring
  map_smul' a p := by ext <;> simp; ring

private noncomputable def model : BoostFramework where
  boost := shear
  boost_zero := by ext <;> simp [shear]
  vadd := (· + ·)
  boost_comp := by intro v w; ext <;> simp [shear]; ring
  mixes := by intro v _; exact ⟨1, 0, one_ne_zero⟩
  rho := fun p => Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ => 1) p.1
  rho_nontrivial := by exact ⟨(0, 0), by simp⟩
  integrable_frame := by
    intro v t
    change (∫ x : ℝ, Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ => (1 : ℝ)) x) = 1
    simp [integral_indicator measurableSet_Icc]

theorem solution : ¬ (∀ (F : BoostFramework),
    ∃ c : ℝ, 0 < c ∧ ∀ v w : ℝ, F.vadd v w = (v + w) / (1 + v * w / c ^ 2)) := by
  intro claim
  obtain ⟨c, hc, h⟩ := claim model
  have e := h 1 1
  change (1 : ℝ) + 1 = (1 + 1) / (1 + 1 * 1 / c ^ 2) at e
  field_simp at e
  linarith
