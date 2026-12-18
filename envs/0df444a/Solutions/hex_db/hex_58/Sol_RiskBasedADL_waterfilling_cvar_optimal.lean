-- Prove2me | solution 1 for RiskBasedADL.waterfilling_cvar_optimal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:18:10.252482+00:00
-- url     : https://prove2.me/submissions/59480c4c-f2a5-4700-9486-c404f69bf9ff

import Mathlib
import Definitions.hex_c0.hex_f7.Def_RiskBasedADL_SingleAsset
import Definitions.hex_f7.hex_56.Def_RiskBasedADL_PriceModel
import Definitions.hex_16.hex_40.Def_RiskBasedADL_CVaR
import Theorems.hex_21.hex_74.Thm_RiskBasedADL_waterfilling_optimal_monotone_risk

open MeasureTheory ProbabilityTheory Set

namespace RBADL_CVAR

/-- left quantile of a measure on ℝ -/
noncomputable def qf (μ : Measure ℝ) (u : ℝ) : ℝ := sInf {z : ℝ | u ≤ cdf μ z}

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

theorem qf_nonempty {u : ℝ} (hu : u < 1) : {z : ℝ | u ≤ cdf μ z}.Nonempty := by
  obtain ⟨z, hz⟩ := ((tendsto_order.1 (tendsto_cdf_atTop μ)).1 u hu).exists
  exact ⟨z, hz.le⟩

theorem qf_bdd {u : ℝ} (hu : 0 < u) : BddBelow {z : ℝ | u ≤ cdf μ z} := by
  obtain ⟨z0, hz0⟩ := Filter.eventually_atBot.1 ((tendsto_order.1 (tendsto_cdf_atBot μ)).2 u hu)
  refine ⟨z0, fun z hz => ?_⟩
  by_contra h
  push Not at h
  have := hz0 z h.le
  simp only [mem_ofPred_eq] at hz
  linarith

theorem qf_mem {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) : u ≤ cdf μ (qf μ u) := by
  by_contra h
  push Not at h
  set a := qf μ u
  have hrc := (cdf μ).right_continuous a
  have hev : ∀ᶠ z in nhdsWithin a (Ici a), cdf μ z < u :=
    (tendsto_order.1 hrc).2 u h
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
  have : a < a + ε := by linarith
  obtain ⟨z, hz, hzlt⟩ := exists_lt_of_csInf_lt (qf_nonempty μ hu1) this
  have hza : a ≤ z := csInf_le (qf_bdd μ hu0) hz
  have h1 : cdf μ (a + ε / 2) < u := by
    apply hball
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
    · show a ≤ a + ε / 2; linarith
  by_cases hz2 : z ≤ a + ε / 2
  · have := monotone_cdf μ hz2
    simp only [mem_ofPred_eq] at hz
    linarith
  · push Not at hz2
    have h2 : cdf μ z < u := by
      apply hball
      refine ⟨?_, hza⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
    simp only [mem_ofPred_eq] at hz
    linarith

theorem qf_le_iff {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (z : ℝ) : qf μ u ≤ z ↔ u ≤ cdf μ z := by
  constructor
  · intro h; exact (qf_mem μ hu0 hu1).trans (monotone_cdf μ h)
  · intro h; exact csInf_le (qf_bdd μ hu0) h

theorem qf_monotoneOn : MonotoneOn (qf μ) (Ioo 0 1) := by
  intro u hu u' hu' huu'
  apply csInf_le_csInf (qf_bdd μ hu.1) (qf_nonempty μ hu'.2)
  intro z hz
  simp only [mem_ofPred_eq] at hz ⊢
  linarith

theorem qf_map : (volume.restrict (Ioo (0:ℝ) 1)).map (qf μ) = μ := by
  have hae : AEMeasurable (qf μ) (volume.restrict (Ioo (0:ℝ) 1)) :=
    aemeasurable_restrict_of_monotoneOn measurableSet_Ioo (qf_monotoneOn μ)
  refine Measure.ext_of_Iic _ _ (fun a => ?_)
  rw [Measure.map_apply_of_aemeasurable hae measurableSet_Iic,
    Measure.restrict_apply' measurableSet_Ioo, ← ofReal_cdf]
  set c := cdf μ a
  have hc0 : 0 ≤ c := cdf_nonneg μ a
  have hc1 : c ≤ 1 := cdf_le_one μ a
  have hset : qf μ ⁻¹' Iic a ∩ Ioo 0 1 = Ioo 0 1 ∩ Iic c := by
    ext u
    simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioo]
    constructor
    · rintro ⟨h, h0, h1⟩; exact ⟨⟨h0, h1⟩, (qf_le_iff μ h0 h1 a).1 h⟩
    · rintro ⟨⟨h0, h1⟩, h⟩; exact ⟨(qf_le_iff μ h0 h1 a).2 h, h0, h1⟩
  rw [hset]
  rcases lt_or_eq_of_le hc1 with h | h
  · have : Ioo (0:ℝ) 1 ∩ Iic c = Ioc 0 c := by
      ext u; simp only [mem_inter_iff, mem_Ioo, mem_Iic, mem_Ioc]
      constructor
      · rintro ⟨⟨h0, _⟩, h2⟩; exact ⟨h0, h2⟩
      · rintro ⟨h0, h2⟩; exact ⟨⟨h0, by linarith⟩, h2⟩
    rw [this, Real.volume_Ioc, sub_zero]
  · have : Ioo (0:ℝ) 1 ∩ Iic c = Ioo 0 1 := by
      ext u; simp only [mem_inter_iff, mem_Ioo, mem_Iic]
      constructor
      · rintro ⟨h0, _⟩; exact h0
      · rintro ⟨h0, h1⟩; exact ⟨⟨h0, h1⟩, by linarith⟩
    rw [this, Real.volume_Ioo, h, sub_zero]

theorem qf_integrableOn (hμ : Integrable id μ) : IntegrableOn (qf μ) (Ioo 0 1) := by
  have hae : AEMeasurable (qf μ) (volume.restrict (Ioo (0:ℝ) 1)) :=
    aemeasurable_restrict_of_monotoneOn measurableSet_Ioo (qf_monotoneOn μ)
  have h := hμ
  rw [← qf_map μ] at h
  exact (integrable_map_measure measurable_id.aestronglyMeasurable hae).1 h

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

theorem prob_eq_cdf {Z : Ω → ℝ} (hZ : AEMeasurable Z P) (z : ℝ) :
    P.real {ω | Z ω ≤ z} = cdf (P.map Z) z := by
  haveI := Measure.isProbabilityMeasure_map hZ
  rw [cdf_eq_real, Measure.real, Measure.real,
    Measure.map_apply_of_aemeasurable hZ measurableSet_Iic]
  rfl

theorem VaR_eq_qf {Z : Ω → ℝ} (hZ : AEMeasurable Z P) (u : ℝ) :
    RiskBasedADL.VaR P Z u = qf (P.map Z) u := by
  unfold RiskBasedADL.VaR qf
  simp_rw [prob_eq_cdf P hZ]

theorem VaR_integrableOn {Z : Ω → ℝ} (hZ : Integrable Z P) {β : ℝ} (hβ : 0 ≤ β) :
    IntegrableOn (fun u => RiskBasedADL.VaR P Z u) (Ioo β 1) := by
  have hae := hZ.aemeasurable
  haveI := Measure.isProbabilityMeasure_map hae
  have hid : Integrable id (P.map Z) :=
    (integrable_map_measure measurable_id.aestronglyMeasurable hae).2 hZ
  have := (qf_integrableOn (P.map Z) hid).mono_set (Ioo_subset_Ioo_left hβ)
  simp_rw [VaR_eq_qf P hae]
  exact this

theorem VaR_mono {Z₁ Z₂ : Ω → ℝ} (h1 : Integrable Z₁ P) (h2 : Integrable Z₂ P)
    (h : Z₁ ≤ᵐ[P] Z₂) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    RiskBasedADL.VaR P Z₁ u ≤ RiskBasedADL.VaR P Z₂ u := by
  have hae1 := h1.aemeasurable
  have hae2 := h2.aemeasurable
  haveI := Measure.isProbabilityMeasure_map hae1
  haveI := Measure.isProbabilityMeasure_map hae2
  rw [VaR_eq_qf P hae1, VaR_eq_qf P hae2]
  apply csInf_le_csInf (qf_bdd _ hu0) (qf_nonempty _ hu1)
  intro z hz
  simp only [mem_ofPred_eq] at hz ⊢
  rw [← prob_eq_cdf P hae1, ← prob_eq_cdf P hae2] at *
  refine hz.trans ?_
  have : P {ω | Z₂ ω ≤ z} ≤ P {ω | Z₁ ω ≤ z} :=
    measure_mono_ae (h.mono fun ω hω (h2 : Z₂ ω ≤ z) => hω.trans h2)
  exact ENNReal.toReal_mono (measure_ne_top _ _) this

theorem CVaR_mono {Z₁ Z₂ : Ω → ℝ} (h1 : Integrable Z₁ P) (h2 : Integrable Z₂ P)
    (h : Z₁ ≤ᵐ[P] Z₂) {β : ℝ} (hβ : β ∈ Ioo (0:ℝ) 1) :
    RiskBasedADL.CVaR P Z₁ β ≤ RiskBasedADL.CVaR P Z₂ β := by
  unfold RiskBasedADL.CVaR
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 (by linarith [hβ.2]))
  apply setIntegral_mono_on (VaR_integrableOn P h1 hβ.1.le) (VaR_integrableOn P h2 hβ.1.le)
    measurableSet_Ioo
  intro u hu
  exact VaR_mono P h1 h2 h (lt_trans hβ.1 hu.1) hu.2

end RBADL_CVAR

open RiskBasedADL in
theorem solution {n : ℕ} (M : SingleAssetModel n) (h21 : M.Assumption21) (h22 : M.Assumption22)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (pT : Ω → ℝ)
    (h23 : Assumption23 P M.pτ pT) (β : ℝ) (hβ : β ∈ Set.Ioo 0 1) (tstar : ℝ) (hG : M.G tstar = M.Q) :
    M.SolvesCVaR P pT β (M.yCap tstar) := by
  have hρ : IsMonotoneRiskMeasure P (fun Z => ((CVaR P Z β : ℝ) : EReal)) := by
    intro Z₁ Z₂ h1 h2 h
    exact EReal.coe_le_coe_iff.2 (RBADL_CVAR.CVaR_mono P h1 h2 h hβ)
  obtain ⟨hf, hopt⟩ := waterfilling_optimal_monotone_risk M h21 h22 P pT h23 _ hρ tstar hG
  exact ⟨hf, fun y hy => EReal.coe_le_coe_iff.1 (hopt y hy)⟩
