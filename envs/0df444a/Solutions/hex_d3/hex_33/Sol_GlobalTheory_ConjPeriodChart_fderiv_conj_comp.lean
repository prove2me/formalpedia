-- Prove2me | solution 1 for GlobalTheory.ConjPeriodChart.fderiv_conj_comp
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-09T10:10:30.151021+00:00
-- url     : https://prove2.me/submissions/f5af3a25-1ad1-4d1d-b043-fa49a8cdd82b

import Mathlib

open CategoryTheory AlgebraicGeometry Set Matrix MeasureTheory MonObj Filter Topology
open scoped ContDiff Real CategoryTheory.Obj ComplexOrder
noncomputable section

theorem solution {g : ℕ} (G : (Fin g → ℂ) → ℂ) (x u : Fin g → ℂ) :
    fderiv ℂ (fun z => starRingEnd ℂ (G (star z))) x u = starRingEnd ℂ (fderiv ℂ G (star x) (star u)) := by
  let Lm : ((Fin g → ℂ) →L[ℂ] ℂ) → ((Fin g → ℂ) →L[ℂ] ℂ) := fun F' =>
    ((starL ℂ : ℂ ≃L⋆[ℂ] ℂ) : ℂ →L⋆[ℂ] ℂ).comp
      (F'.comp ((starL ℂ : (Fin g → ℂ) ≃L⋆[ℂ] (Fin g → ℂ)) : (Fin g → ℂ) →L⋆[ℂ] (Fin g → ℂ)))
  have hLm : ∀ F' v, Lm F' v = starRingEnd ℂ (F' (star v)) := fun F' v => rfl
  have key : ∀ (F : (Fin g → ℂ) → ℂ) (y : Fin g → ℂ) (F' : (Fin g → ℂ) →L[ℂ] ℂ),
      HasFDerivAt F F' (star y) → HasFDerivAt (fun z => starRingEnd ℂ (F (star z))) (Lm F') y := by
    intro F y F' hF
    rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hF ⊢
    have ht : Tendsto (fun h : Fin g → ℂ => star h) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_star.tendsto (0 : Fin g → ℂ))
    have h1 := hF.comp_tendsto ht
    have h2 : (fun h : Fin g → ℂ => star h) =O[𝓝 0] (fun h => h) :=
      Asymptotics.isBigO_of_le _ (fun h => by rw [norm_star])
    have h3 := Asymptotics.isLittleO_norm_left.mpr (h1.trans_isBigO h2)
    refine Asymptotics.isLittleO_norm_left.mp (h3.congr_left fun h => ?_)
    simp only [Function.comp_apply, hLm, star_add, ← map_sub, Complex.norm_conj]
  by_cases hd : DifferentiableAt ℂ G (star x)
  · rw [(key G x _ hd.hasFDerivAt).fderiv, hLm]
  · have hnd : ¬ DifferentiableAt ℂ (fun z => starRingEnd ℂ (G (star z))) x := by
      intro hd'
      have := (key _ (star x) _ (by rw [star_star]; exact hd'.hasFDerivAt)).differentiableAt
      simp only [star_star, Complex.conj_conj] at this
      exact hd this
    rw [fderiv_zero_of_not_differentiableAt hnd, fderiv_zero_of_not_differentiableAt hd]
    simp
