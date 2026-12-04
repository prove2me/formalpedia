-- Prove2me | solution 1 for RoughSurfaceScattering.layer_potential_h1_bound_lower
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T14:09:32.854819+00:00
-- url     : https://prove2.me/submissions/528edb24-dd37-4403-9c8b-3b7dd18d9cf9
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_27.hex_76.Thm_RoughSurfaceScattering_layer_potential_bc1_bound_lower

open MeasureTheory
open RoughSurfaceScattering

theorem solution (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k μ : ℝ) (hk : 0 < k)
    (hμ : 0 < μ) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hp : ℝ) (hhp : fsup f < hp)
    (D0 : Set R2) (hD0 : IsOpen D0) (hb : Bornology.IsBounded D0) (hsub : D0 ⊆ Dminus f) :
    ∃ C : ℝ, ∀ φ ψ : ℝ → ℂ, IsBC1AlphaGam f α φ → IsBC0AlphaGam f α ψ →
      h1Norm D0 (fun x => (μ : ℂ)⁻¹ * (doubleLayer f k hp (-1) φ x + singleLayer f k hp (-1) ψ x)) ≤
        ENNReal.ofReal (C * (holderNorm1 f α φ + holderNorm0 f α ψ)) := by
  obtain ⟨C, hC⟩ := layer_potential_bc1_bound_lower f hf k μ hk hμ α hα0 hα1 hp hhp D0 hD0 hb hsub
  have hV : volume D0 ≠ ⊤ := hb.measure_lt_top.ne
  set V := (volume D0).toReal
  set C0 := max C 0
  refine ⟨C0 * Real.sqrt (3 * V), fun φ ψ hφ hψ => ?_⟩
  set H := holderNorm1 f α φ + holderNorm0 f α ψ
  have h0 : ∀ {E : Type} [NormedAddCommGroup E] (g : ℝ → E), 0 ≤ holderNorm0 f α g := by
    intro E _ g
    exact add_nonneg (Real.iSup_nonneg fun _ => norm_nonneg _)
      (Real.iSup_nonneg fun _ => div_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
  have hH : 0 ≤ H := add_nonneg (add_nonneg (Real.iSup_nonneg fun _ => norm_nonneg _) (h0 _)) (h0 _)
  set P : R2 → ℂ := fun x => (μ : ℂ)⁻¹ * (doubleLayer f k hp (-1) φ x + singleLayer f k hp (-1) ψ x)
  set b : ℝ := C0 * H
  have hb0 : 0 ≤ b := mul_nonneg (le_max_right _ _) hH
  have hle : ∀ v : ℝ, v ≤ C * H → v ≤ b := fun v hv =>
    le_trans hv (mul_le_mul_of_nonneg_right (le_max_left _ _) hH)
  have hpt : ∀ x ∈ D0, ‖P x‖ₑ ^ 2 + ‖fderiv ℝ P x (EuclideanSpace.single 0 1)‖ₑ ^ 2 +
      ‖fderiv ℝ P x (EuclideanSpace.single 1 1)‖ₑ ^ 2 ≤ 3 * ENNReal.ofReal b ^ 2 := by
    intro x hx
    obtain ⟨h1, h2⟩ := hC φ ψ hφ hψ x hx
    have e1 : ‖P x‖ₑ ≤ ENNReal.ofReal b := by
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hle _ h1)
    have e2 : ∀ i : Fin 2, ‖fderiv ℝ P x (EuclideanSpace.single i 1)‖ₑ ≤ ENNReal.ofReal b := by
      intro i
      rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal (le_trans (ContinuousLinearMap.le_opNorm _ _) ?_)
      rw [EuclideanSpace.norm_single, norm_one, mul_one]
      exact hle _ h2
    calc _ ≤ ENNReal.ofReal b ^ 2 + ENNReal.ofReal b ^ 2 + ENNReal.ofReal b ^ 2 := by
          gcongr
          · exact e2 0
          · exact e2 1
      _ = 3 * ENNReal.ofReal b ^ 2 := by ring
  have hint : ∫⁻ x in D0, (‖P x‖ₑ ^ 2 + ‖fderiv ℝ P x (EuclideanSpace.single 0 1)‖ₑ ^ 2 +
      ‖fderiv ℝ P x (EuclideanSpace.single 1 1)‖ₑ ^ 2) ≤ 3 * ENNReal.ofReal b ^ 2 * volume D0 := by
    calc _ ≤ ∫⁻ x in D0, 3 * ENNReal.ofReal b ^ 2 := setLIntegral_mono measurable_const hpt
      _ = _ := setLIntegral_const _ _
  have hrw : 3 * ENNReal.ofReal b ^ 2 * volume D0 = ENNReal.ofReal (3 * b ^ 2 * V) := by
    have e1 : ENNReal.ofReal (3 * b ^ 2 * V) = ENNReal.ofReal (3 * b ^ 2) * ENNReal.ofReal V :=
      ENNReal.ofReal_mul (by positivity)
    have e2 : ENNReal.ofReal (3 * b ^ 2) = ENNReal.ofReal 3 * ENNReal.ofReal (b ^ 2) :=
      ENNReal.ofReal_mul (by norm_num)
    rw [e1, e2, ENNReal.ofReal_toReal hV, ENNReal.ofReal_pow hb0]
    norm_num
  unfold h1Norm
  calc _ ≤ ENNReal.ofReal (3 * b ^ 2 * V) ^ (1 / 2 : ℝ) := by
        rw [← hrw]; exact ENNReal.rpow_le_rpow hint (by norm_num)
    _ = ENNReal.ofReal (Real.sqrt (3 * b ^ 2 * V)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.sqrt_eq_rpow]
    _ = ENNReal.ofReal (C0 * Real.sqrt (3 * V) * H) := by
        congr 1
        have : 3 * b ^ 2 * V = b ^ 2 * (3 * V) := by ring
        rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hb0]
        ring
