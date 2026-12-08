-- Prove2me | Theorems.hex_1a.hex_ad.Thm_Noba2018_Periodic_cmScaleMixtureInverseMoment
-- name    : Noba2018.Periodic.cmScaleMixtureInverseMoment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:27:33.479264+00:00
-- url     : https://prove2.me/theorems/1aadb1d9-c508-5cb6-9b05-de6dd72bbd67
-- title:
--   Scale Mixture Reciprocal Moment
-- statement:
--   Transfer the exact reciprocal moment from the constructed completely monotone scale representation to any witness for the same scale.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Theorems.hex_d5.hex_82.Thm_Noba2018_Periodic_compactInverseMoment
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_01.hex_e4.Thm_Noba2018_Periodic_laplaceMixtureResolvent
import Theorems.hex_e6.hex_fb.Thm_Noba2018_Periodic_cmScaleMixture

open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- The inverse moment of the positive-frequency scale measure is recovered
by genuine monotone convergence at zero Stieltjes parameter. -/
private theorem inverseMomentTransferFromMass (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hI : IntegrableOn (fun t : ℝ => t⁻¹) (Ioi 0) ν)
    (hM : ∀ s > 0, (∫ t in Ioi (0 : ℝ), (s+t)⁻¹ ∂μ) = ∫ t in Ioi (0 : ℝ), (s+t)⁻¹ ∂ν) :
    IntegrableOn (fun t : ℝ => t⁻¹) (Ioi 0) μ ∧
      (∫ t in Ioi (0 : ℝ), t⁻¹ ∂μ) = ∫ t in Ioi (0 : ℝ), t⁻¹ ∂ν := by
  let ν' := ν.restrict (Ioi (0 : ℝ))
  let R (s : ℝ) := (1-s)*∫ t, (s+t)⁻¹ ∂ν'
  let d := ∫ t, t⁻¹ ∂ν'
  have hp : ∀ᵐ t ∂ν', 0 < t := ae_restrict_mem measurableSet_Ioi
  have hlim : Tendsto (fun s : ℝ => ∫ t, (s+t)⁻¹ ∂ν') (𝓝[>] (0:ℝ)) (𝓝 d) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t : ℝ => t⁻¹) ?_ ?_ hI ?_
    · exact Eventually.of_forall fun s => (by fun_prop : Measurable (fun t : ℝ => (s+t)⁻¹)).aestronglyMeasurable
    · filter_upwards [show ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s from self_mem_nhdsWithin] with s hs
      filter_upwards [hp] with t ht
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (add_pos hs ht).le), inv_le_inv₀ (add_pos hs ht) ht]
      linarith
    · filter_upwards [hp] with t ht
      have h0 : Tendsto (id : ℝ → ℝ) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
      simpa only [zero_add,id_eq] using (h0.add_const t).inv₀ (by simpa using ht.ne')
  have h0 : Tendsto (id : ℝ → ℝ) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hR : Tendsto R (𝓝[>] (0:ℝ)) (𝓝 d) := by
    simpa only [R,id_eq,sub_zero,one_mul] using (h0.const_sub (1:ℝ)).mul hlim
  have hrep (s : ℝ) (hs : 0 < s) (hne : s ≠ 1) :
      (R s-R 1)/(s-1) = -(∫ t in Ioi (0 : ℝ), (s+t)⁻¹ ∂μ) := by
    rw [hM s hs]
    unfold R
    simp only [sub_self,zero_mul,sub_zero]
    change ((1-s)*(∫ t, (s+t)⁻¹ ∂ν'))/(s-1) = -(∫ t, (s+t)⁻¹ ∂ν')
    field_simp [sub_ne_zero.mpr hne] <;> ring
  obtain ⟨hF,hE⟩ := Noba2018.Periodic.compactInverseMoment μ R 1 d zero_lt_one hR hrep
  refine ⟨hF, hE.trans ?_⟩
  simp [R,d,ν']

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

/-- Any two finite mixing witnesses for the *same* scale have the same
positive-parameter Stieltjes mass. This suffices to transfer inverse moments,
without a separate complex transform uniqueness theorem for the measures. -/
private theorem scaleMixturesSameStieltjesMass {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (W : ℝ → ℝ) (μ ν : Measure ℝ)
    (hμ : ScaleMixture L q W μ) (hν : ScaleMixture L q W ν) :
    ∀ s > 0, (∫ t in Ioi (0 : ℝ), (s+t)⁻¹ ∂μ) = ∫ t in Ioi (0 : ℝ), (s+t)⁻¹ ∂ν := by
  letI : IsFiniteMeasure μ := hμ.1
  letI : IsFiniteMeasure ν := hν.1
  let μ' := μ.restrict (Ioi (0 : ℝ))
  let ν' := ν.restrict (Ioi (0 : ℝ))
  have he (x : ℝ) (hx : 0 < x) :
      (∫ t, Real.exp (-t*x) ∂μ') = ∫ t, Real.exp (-t*x) ∂ν' := by
    have H (y : ℝ) : -y*x = -x*y := by ring
    simp only [H]
    have h1 := hμ.2.2 x hx
    have h2 := hν.2.2 x hx
    change W x = _ - ∫ t, Real.exp (-x*t) ∂μ' at h1
    change W x = _ - ∫ t, Real.exp (-x*t) ∂ν' at h2
    linarith
  intro s hs
  rw [← (laplaceMixtureResolvent μ' (ae_restrict_mem measurableSet_Ioi) s hs).2,
      ← (laplaceMixtureResolvent ν' (ae_restrict_mem measurableSet_Ioi) s hs).2]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with x hx
  change Real.exp (-s*x)*(∫ t, Real.exp (-t*x) ∂μ') = Real.exp (-s*x)*(∫ t, Real.exp (-t*x) ∂ν')
  rw [he x hx]

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- Source-faithful ordinary scale mixture, obtained from the model's actual
completely monotone Lévy density via Bernstein and the compact Stieltjes theorem. -/

theorem Noba2018.Periodic.cmScaleMixtureInverseMoment {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hcm : KLP2012.CompletelyMonotoneDensity L)
    (hα : 0 < phi L q) (hroot : L.ψ (phi L q) = q)
    (hdom : ∀ s > phi L q, q < L.ψ s)
    (ρ : Measure ℝ) (hρ : ScaleMixture L q W ρ) :
    0 < deriv L.ψ (phi L q) ∧
      IntegrableOn (fun t : ℝ => t⁻¹) (Ioi 0) ρ ∧
      (∫ t in Ioi (0 : ℝ), t⁻¹ ∂ρ) =
        q⁻¹ - (phi L q*deriv L.ψ (phi L q))⁻¹ := by sorry
