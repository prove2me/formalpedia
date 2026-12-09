-- Prove2me | solution 1 for Noba2018.Periodic.scaleMixturesSameStieltjesMass
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-08T22:45:49.240652+00:00
-- url     : https://prove2.me/submissions/12275166-120f-4071-b3fa-b55e14a771a6

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_01.hex_e4.Thm_Noba2018_Periodic_laplaceMixtureResolvent

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (W : ℝ → ℝ) (μ ν : Measure ℝ)
    (hμ : ScaleMixture L q W μ) (hν : ScaleMixture L q W ν) :
    ∀ s > 0, (∫ t in Ioi (0 : ℝ), (s+t)⁻¹ ∂μ) = ∫ t in Ioi (0 : ℝ), (s+t)⁻¹ ∂ν := by
  intro s hs
  obtain ⟨hμfin, hμnull, hμW⟩ := hμ
  obtain ⟨hνfin, hνnull, hνW⟩ := hν
  haveI : IsFiniteMeasure μ := hμfin
  haveI : IsFiniteMeasure ν := hνfin
  have hμae : ∀ᵐ t ∂μ, 0 < t := by
    rw [MeasureTheory.ae_iff]
    have hset : {t : ℝ | ¬0 < t} = Iic 0 := by ext t; simp [not_lt]
    rw [hset]; exact hμnull
  have hνae : ∀ᵐ t ∂ν, 0 < t := by
    rw [MeasureTheory.ae_iff]
    have hset : {t : ℝ | ¬0 < t} = Iic 0 := by ext t; simp [not_lt]
    rw [hset]; exact hνnull
  have hμmem : ∀ᵐ t ∂μ, t ∈ Ioi (0 : ℝ) := hμae
  have hνmem : ∀ᵐ t ∂ν, t ∈ Ioi (0 : ℝ) := hνae
  have hμrestr : μ.restrict (Ioi (0 : ℝ)) = μ :=
    Measure.restrict_eq_self_of_ae_mem hμmem
  have hνrestr : ν.restrict (Ioi (0 : ℝ)) = ν :=
    Measure.restrict_eq_self_of_ae_mem hνmem
  -- The full Laplace transforms agree for every positive parameter.
  have hM : ∀ x : ℝ, 0 < x →
      (∫ t, Real.exp (-t * x) ∂μ) = ∫ t, Real.exp (-t * x) ∂ν := by
    intro x hx
    have hexp : ∀ t : ℝ, Real.exp (-t * x) = Real.exp (-x * t) :=
      fun t => congrArg Real.exp (by ring)
    have eμ : (∫ t, Real.exp (-t * x) ∂μ)
        = ∫ t in Ioi (0 : ℝ), Real.exp (-x * t) ∂μ := by
      calc (∫ t, Real.exp (-t * x) ∂μ) = ∫ t, Real.exp (-x * t) ∂μ :=
            integral_congr_ae (ae_of_all _ hexp)
        _ = ∫ t in Ioi (0 : ℝ), Real.exp (-x * t) ∂μ := by rw [hμrestr]
    have eν : (∫ t, Real.exp (-t * x) ∂ν)
        = ∫ t in Ioi (0 : ℝ), Real.exp (-x * t) ∂ν := by
      calc (∫ t, Real.exp (-t * x) ∂ν) = ∫ t, Real.exp (-x * t) ∂ν :=
            integral_congr_ae (ae_of_all _ hexp)
        _ = ∫ t in Ioi (0 : ℝ), Real.exp (-x * t) ∂ν := by rw [hνrestr]
    rw [eμ, eν]
    have h1 := hμW x hx
    have h2 := hνW x hx
    linarith
  -- Apply the (proved) Laplace-mixture resolvent identity to each measure.
  obtain ⟨_, hresμ⟩ := Noba2018.Periodic.laplaceMixtureResolvent μ hμae s hs
  obtain ⟨_, hresν⟩ := Noba2018.Periodic.laplaceMixtureResolvent ν hνae s hs
  dsimp only at hresμ hresν
  have hfull : (∫ t, (s + t)⁻¹ ∂μ) = ∫ t, (s + t)⁻¹ ∂ν := by
    rw [← hresμ, ← hresν]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    exact congrArg (fun y => Real.exp (-s * x) * y) (hM x hx)
  -- Convert the full integrals back to integrals over `Ioi 0`.
  have cμ : (∫ t in Ioi (0 : ℝ), (s + t)⁻¹ ∂μ) = ∫ t, (s + t)⁻¹ ∂μ := by
    rw [hμrestr]
  have cν : (∫ t in Ioi (0 : ℝ), (s + t)⁻¹ ∂ν) = ∫ t, (s + t)⁻¹ ∂ν := by
    rw [hνrestr]
  rw [cμ, cν, hfull]
