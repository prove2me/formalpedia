-- Prove2me | solution 1 for JHolomorphic.hasWeakPartialsOn_univ_of_lipschitzWith
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-27T10:21:37.989181+00:00
-- url     : https://prove2.me/submissions/57d2b406-e596-498a-a786-44a74504df4e

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.ContDiff.RCLike



namespace JHolomorphic

open MeasureTheory
open scoped NNReal

/-- A globally Lipschitz real function on `ℂ` has its pointwise partial derivatives
`fderiv ℝ f z 1`, `fderiv ℝ f z i` as weak partial derivatives on `ℂ`. -/
theorem hasWeakPartialsOn_univ_of_lipschitzWith_aux {f : ℂ → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) :
    HasWeakPartialsOn Set.univ f (fun z => fderiv ℝ f z 1) (fun z => fderiv ℝ f z Complex.I) := by
  intro φ hφ hφc _
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hφc hφ (by simp)
  have key : ∀ v : ℂ, ∫ z, fderiv ℝ φ z v • f z = -∫ z, φ z • fderiv ℝ f z v := by
    intro v
    have h := hf.integral_lineDeriv_mul_eq (μ := volume) hC hφc v
    have hl : ∀ᵐ x ∂volume, lineDeriv ℝ f x v * φ x = φ x • fderiv ℝ f x v := by
      filter_upwards [hf.ae_differentiableAt (μ := volume)] with x hx
      rw [hx.lineDeriv_eq_fderiv, smul_eq_mul, mul_comm]
    have hr : ∀ x, lineDeriv ℝ φ x (-v) * f x = -(fderiv ℝ φ x v • f x) := by
      intro x
      rw [((hφ.differentiable (by simp)) x).lineDeriv_eq_fderiv, map_neg, smul_eq_mul, neg_mul]
    rw [integral_congr_ae hl] at h
    simp_rw [hr, integral_neg] at h
    rw [h, neg_neg]
  exact ⟨key 1, key Complex.I⟩

end JHolomorphic

open JHolomorphic

open MeasureTheory
open scoped NNReal

theorem solution {f : ℂ → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) :
    HasWeakPartialsOn Set.univ f (fun z => fderiv ℝ f z 1) (fun z => fderiv ℝ f z Complex.I) :=
  JHolomorphic.hasWeakPartialsOn_univ_of_lipschitzWith_aux hf
