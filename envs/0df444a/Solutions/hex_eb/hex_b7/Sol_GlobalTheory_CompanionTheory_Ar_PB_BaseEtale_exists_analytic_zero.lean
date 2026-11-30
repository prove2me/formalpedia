-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.BaseEtale.exists_analytic_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:33:16.934849+00:00
-- url     : https://prove2.me/submissions/8365a201-df41-4fd5-9ba4-92578ae5b2c8

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_15.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsImg
import Definitions.hex_4a.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PtsOverPt
import Definitions.hex_5b.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsValueAtOfTorus
import Definitions.hex_a3.hex_df.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AevalNeZeroOfNotMem
import Definitions.hex_ec.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Values
import Definitions.hex_27.hex_51.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticSeventh
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.BaseEtale
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
namespace GlobalTheory.CompanionTheory.Ar.PB.BaseEtale
theorem _root_.solution (f : W × ℂ → ℂ) (p : W × ℂ) (hf : AnalyticAt ℂ f p) (hp : f p = 0)
    (hd : fderiv ℂ f p ((0 : W), (1 : ℂ)) ≠ 0) :
    ∃ (U : Set W) (ε : ℝ) (r : W → ℂ), IsOpen U ∧ p.1 ∈ U ∧ 0 < ε ∧ AnalyticOnNhd ℂ r U ∧
      ∀ w ∈ U, ∀ θ : ℂ, ‖θ - p.2‖ < ε → f (w, θ) = 0 → θ = r w := by
  set A := fderiv ℂ f p with hA
  let Lm : W × ℂ →L[ℂ] W × ℂ := (ContinuousLinearMap.fst ℂ W ℂ).prod A
  have hinj : Function.Injective Lm := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨h, τ⟩ hv
    have h1 : h = 0 := congrArg Prod.fst hv
    have h2 : A (h, τ) = 0 := congrArg Prod.snd hv
    subst h1
    have h3 : ((0 : W), τ) = τ • ((0 : W), (1 : ℂ)) := by simp
    rw [h3, map_smul, smul_eq_mul] at h2
    have h4 : τ = 0 := (mul_eq_zero.1 h2).resolve_right hd
    simp [h4]
  have hsurj : Function.Surjective Lm := by
    rintro ⟨u, c⟩
    refine ⟨(u, (c - A (u, 0)) / A ((0 : W), (1 : ℂ))), ?_⟩
    have h3 : (u, (c - A (u, 0)) / A ((0 : W), (1 : ℂ))) =
        (u, (0 : ℂ)) + ((c - A (u, 0)) / A ((0 : W), (1 : ℂ))) • ((0 : W), (1 : ℂ)) := by simp
    refine Prod.ext rfl ?_
    show A _ = c
    rw [h3, map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hd]
    ring
  let Le := ContinuousLinearEquiv.ofBijective Lm (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr hsurj)
  have hLe : (Le : W × ℂ →L[ℂ] W × ℂ) = Lm := ContinuousLinearEquiv.coe_ofBijective _ _ _
  let φ : W × ℂ → W × ℂ := fun x => (x.1, f x)
  have hφ : HasStrictFDerivAt φ (Le : W × ℂ →L[ℂ] W × ℂ) p := by
    rw [hLe]
    exact (ContinuousLinearMap.fst ℂ W ℂ).hasStrictFDerivAt.prodMk hf.hasStrictFDerivAt
  let Φ := hφ.toOpenPartialHomeomorph φ
  have hΦ : ∀ x, Φ x = (x.1, f x) := fun x => rfl
  have hpS : p ∈ Φ.source := hφ.mem_toOpenPartialHomeomorph_source
  have hφan : AnalyticAt ℂ Φ p := ((ContinuousLinearMap.fst ℂ W ℂ).analyticAt p).prod hf
  have hsymm : AnalyticAt ℂ Φ.symm (Φ p) :=
    Φ.analyticAt_symm' (i := Le) hpS hφan hφ.hasFDerivAt.fderiv
  obtain ⟨s, hs, hsan⟩ := hsymm.exists_mem_nhds_analyticOnNhd
  obtain ⟨T0, hT0s, hT0o, hT0p⟩ := mem_nhds_iff.mp hs
  have hS : IsOpen (Φ.source ∩ Φ ⁻¹' T0) := Φ.continuousOn.isOpen_inter_preimage Φ.open_source hT0o
  obtain ⟨U1, V1, hU1, hV1, hpU, hpV, hUV⟩ := isOpen_prod_iff.1 hS p.1 p.2 ⟨hpS, hT0p⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV1 _ hpV
  have hΦp : Φ p = (p.1, 0) := by rw [hΦ, hp]
  refine ⟨U1 ∩ {w | (w, (0 : ℂ)) ∈ Φ.target ∩ T0}, ε, fun w => (Φ.symm (w, 0)).2, ?_, ?_, hε, ?_, ?_⟩
  · exact hU1.inter ((Φ.open_target.inter hT0o).preimage (continuous_id.prodMk continuous_const))
  · refine ⟨hpU, ?_⟩
    show (p.1, (0 : ℂ)) ∈ Φ.target ∩ T0
    rw [← hΦp]
    exact ⟨Φ.map_source hpS, hT0p⟩
  · intro w hw
    have h1 : AnalyticAt ℂ (fun w : W => (w, (0 : ℂ))) w := analyticAt_id.prod analyticAt_const
    have h2 : AnalyticAt ℂ (fun w : W => Φ.symm (w, 0)) w :=
      AnalyticAt.comp (f := fun w : W => (w, (0 : ℂ))) (hsan _ (hT0s hw.2.2)) h1
    exact analyticAt_snd.comp h2
  · intro w hw θ hθ h0
    have hmem : (w, θ) ∈ Φ.source ∩ Φ ⁻¹' T0 :=
      hUV ⟨hw.1, hball (by simpa [Metric.mem_ball, dist_eq_norm] using hθ)⟩
    have e : Φ (w, θ) = (w, 0) := by rw [hΦ, h0]
    have := Φ.left_inv hmem.1
    rw [e] at this
    show θ = (Φ.symm (w, 0)).2
    rw [this]
end GlobalTheory.CompanionTheory.Ar.PB.BaseEtale
