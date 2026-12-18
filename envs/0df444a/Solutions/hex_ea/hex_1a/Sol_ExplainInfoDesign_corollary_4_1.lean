-- Prove2me | solution 1 for ExplainInfoDesign.corollary_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:20:01.110378+00:00
-- url     : https://prove2.me/submissions/0c52ecbd-4598-4164-bc91-fe09d17e1600

import Mathlib
import Definitions.hex_26.hex_fc.Def_ExplainInfoDesign_OptSignaling
import Theorems.hex_c3.hex_51.Thm_ExplainInfoDesign_moments_isCompact
import Theorems.hex_47.hex_5c.Thm_ExplainInfoDesign_pooling_improvement
open MeasureTheory Set ExplainInfoDesign

namespace CORHelp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E] [BorelSpace E]

lemma sig_le_one {K : ℕ} (π : Scheme E K) (s : Fin K) (θ : E) : π.sig s θ ≤ 1 := by
  have h := π.sum_sig θ
  rw [← h]
  exact Finset.single_le_sum (f := fun i => π.sig i θ) (fun i _ => π.sig_nonneg i θ)
    (Finset.mem_univ s)

lemma sig_integrable {K : ℕ} (F : Measure E) [IsFiniteMeasure F] (π : Scheme E K) (s : Fin K) :
    Integrable (π.sig s) F := by
  refine (integrable_const (1 : ℝ)).mono' (π.measurable_sig s).aestronglyMeasurable
    (ae_of_all _ fun θ => ?_)
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [π.sig_nonneg s θ], sig_le_one π s θ⟩

lemma sigProb_nonneg {K : ℕ} (F : Measure E) (π : Scheme E K) (s : Fin K) :
    0 ≤ sigProb F π s := integral_nonneg (π.sig_nonneg s)

lemma sum_sigProb {K : ℕ} (F : Measure E) [IsProbabilityMeasure F] (π : Scheme E K) :
    ∑ s, sigProb F π s = 1 := by
  unfold sigProb
  rw [← integral_finsetSum _ (fun s _ => sig_integrable F π s)]
  simp [π.sum_sig]

lemma postMean_mem [FiniteDimensional ℝ E] {K : ℕ} (Θ : Set E) (hΘc : Convex ℝ Θ) (hΘk : IsCompact Θ)
    (F : Measure E) [IsFiniteMeasure F] (hF : F Θᶜ = 0) (π : Scheme E K) (s : Fin K)
    (hp : 0 < sigProb F π s) : postMean F π s ∈ Θ := by
  set f : E → NNReal := fun θ => Real.toNNReal (π.sig s θ) with hf
  have hfm : Measurable f := (π.measurable_sig s).real_toNNReal
  set μ : Measure E := F.withDensity (fun θ => (f θ : ENNReal)) with hμ
  have hμfin : IsFiniteMeasure μ := by
    refine isFiniteMeasure_withDensity_ofReal ?_
    exact (sig_integrable F π s).hasFiniteIntegral
  have hint : ∫ θ, θ ∂μ = ∫ θ, π.sig s θ • θ ∂F := by
    rw [hμ, integral_withDensity_eq_integral_smul hfm]
    refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    simp only [hf, NNReal.smul_def, Real.coe_toNNReal _ (π.sig_nonneg s θ)]
  have hmass : (μ univ).toReal = sigProb F π s := by
    rw [hμ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    unfold sigProb
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (π.sig_nonneg s))
      (π.measurable_sig s).aestronglyMeasurable]
    congr 1
  have hμ0 : μ ≠ 0 := by
    intro h0
    rw [h0] at hmass
    simp at hmass
    linarith
  have hae : ∀ᵐ θ ∂μ, θ ∈ Θ := by
    rw [hμ, ae_withDensity_iff (by fun_prop)]
    have : ∀ᵐ θ ∂F, θ ∈ Θ := by
      rw [ae_iff]; exact hF
    filter_upwards [this] with θ h _ using h
  have hbdd : ∃ C, ∀ θ ∈ Θ, ‖θ‖ ≤ C := hΘk.isBounded.exists_norm_le
  obtain ⟨C, hC⟩ := hbdd
  have hiμ : Integrable (fun θ : E => θ) μ := by
    refine Integrable.of_bound (C := C) aestronglyMeasurable_id ?_
    filter_upwards [hae] with θ h using hC θ h
  haveI : NeZero μ := ⟨hμ0⟩
  have := Convex.average_mem hΘc hΘk.isClosed hae hiμ
  rw [average_eq, hint, measureReal_def, hmass] at this
  exact this

lemma expUtil_mem_Icc [FiniteDimensional ℝ E] {K : ℕ} (Θ : Set E) (hΘc : Convex ℝ Θ) (hΘk : IsCompact Θ)
    (F : Measure E) (hP : IsPrior Θ F) (u : E → ℝ) (hu : ∀ x ∈ Θ, u x ∈ Icc (0 : ℝ) 1)
    (π : Scheme E K) : expUtil F u π ∈ Icc (0 : ℝ) 1 := by
  haveI := hP.isProbability
  have hterm : ∀ s, 0 ≤ sigProb F π s * u (postMean F π s) ∧
      sigProb F π s * u (postMean F π s) ≤ sigProb F π s := by
    intro s
    rcases (sigProb_nonneg F π s).eq_or_lt with h | h
    · rw [← h]; simp
    · have hm := hu _ (postMean_mem Θ hΘc hΘk F hP.null_compl π s h)
      exact ⟨mul_nonneg h.le hm.1, by nlinarith [hm.2]⟩
  constructor
  · exact Finset.sum_nonneg fun s _ => (hterm s).1
  · calc expUtil F u π ≤ ∑ s, sigProb F π s := Finset.sum_le_sum fun s _ => (hterm s).2
      _ = 1 := sum_sigProb F π

def constScheme (K : ℕ) (hK : 1 ≤ K) : Scheme E K where
  sig s _ := if s = ⟨0, hK⟩ then 1 else 0
  measurable_sig s := measurable_const
  sig_nonneg s θ := by split_ifs <;> norm_num
  sum_sig θ := by simp

lemma expUtil_le_of_improve {K : ℕ} (F : Measure E) (u : E → ℝ) (π π' : Scheme E K)
    (hmean : ∀ s, 0 < sigProb F π' s → postMean F π' s = postMean F π s)
    (hw : ∑ s, u (postMean F π s) * sigProb F π s ≤ ∑ s, u (postMean F π s) * sigProb F π' s) :
    expUtil F u π ≤ expUtil F u π' := by
  unfold expUtil
  calc ∑ s, sigProb F π s * u (postMean F π s) = ∑ s, u (postMean F π s) * sigProb F π s := by
        simp [mul_comm]
    _ ≤ ∑ s, u (postMean F π s) * sigProb F π' s := hw
    _ = ∑ s, sigProb F π' s * u (postMean F π' s) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rcases (sigProb_nonneg F π' s).eq_or_lt with h | h
        · rw [← h]; simp
        · rw [hmean s h, mul_comm]

end CORHelp

namespace CORHelp
open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E] [BorelSpace E]

def goodSet (Θ : Set E) : Set (ℝ × E) := {x | 0 ≤ x.1 ∧ (0 < x.1 → x.1⁻¹ • x.2 ∈ Θ)}

lemma h_usc (Θ : Set E) (u : E → ℝ) (hus : UpperSemicontinuousOn u Θ)
    (hu01 : ∀ x ∈ Θ, u x ∈ Icc (0 : ℝ) 1) :
    UpperSemicontinuousOn (fun x : ℝ × E => x.1 * u (x.1⁻¹ • x.2)) (goodSet Θ) := by
  intro x0 hx0 c hc
  have hfst : Tendsto (fun x : ℝ × E => x.1) (𝓝[goodSet Θ] x0) (𝓝 x0.1) :=
    (continuous_fst.tendsto x0).mono_left nhdsWithin_le_nhds
  rcases hx0.1.eq_or_lt with h0 | hpos
  · have hc0 : 0 < c := by simpa [← h0] using hc
    have h1 : ∀ᶠ x in 𝓝[goodSet Θ] x0, x.1 < c :=
      hfst.eventually (gt_mem_nhds (by rw [← h0]; exact hc0))
    filter_upwards [h1, self_mem_nhdsWithin] with x hx hxS
    rcases hxS.1.eq_or_lt with hx0' | hxp
    · rw [← hx0']; simpa using hc0
    · have hm := hu01 _ (hxS.2 hxp)
      nlinarith [hm.1, hm.2]
  · set a := u (x0.1⁻¹ • x0.2) with ha_def
    have ha := hu01 _ (hx0.2 hpos)
    set η := c - x0.1 * a with hη_def
    have hη : 0 < η := by simp only [hη_def]; linarith
    have h1 : ∀ᶠ x in 𝓝[goodSet Θ] x0, x.1 < x0.1 + η / 2 :=
      hfst.eventually (gt_mem_nhds (by linarith))
    have h2 : ∀ᶠ x in 𝓝[goodSet Θ] x0, 0 < x.1 := hfst.eventually (lt_mem_nhds hpos)
    have hφ : Tendsto (fun x : ℝ × E => x.1⁻¹ • x.2) (𝓝[goodSet Θ] x0)
        (𝓝[Θ] (x0.1⁻¹ • x0.2)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : ContinuousAt (fun x : ℝ × E => x.1⁻¹ • x.2) x0 :=
          (continuousAt_fst.inv₀ hpos.ne').smul continuousAt_snd
        exact this.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [h2, self_mem_nhdsWithin] with x hx hxS using hxS.2 hx
    have hδ : a < a + η / (2 * x0.1) := by
      have : 0 < η / (2 * x0.1) := by positivity
      linarith
    have h3 := hφ.eventually (hus _ (hx0.2 hpos) _ hδ)
    filter_upwards [h1, h2, h3, self_mem_nhdsWithin] with x hx1 hx2 hx3 hxS
    have hm := hu01 _ (hxS.2 hx2)
    have hkey : x0.1 * u (x.1⁻¹ • x.2) < x0.1 * a + η / 2 := by
      have := mul_lt_mul_of_pos_left hx3 hpos
      have he : x0.1 * (a + η / (2 * x0.1)) = x0.1 * a + η / 2 := by
        field_simp
      linarith
    have hprod : (x.1 - x0.1) * u (x.1⁻¹ • x.2) ≤ η / 2 * u (x.1⁻¹ • x.2) :=
      mul_le_mul_of_nonneg_right (by linarith) hm.1
    have hprod2 : η / 2 * u (x.1⁻¹ • x.2) ≤ η / 2 := by nlinarith [hm.2]
    show x.1 * u (x.1⁻¹ • x.2) < c
    nlinarith

lemma exists_max [FiniteDimensional ℝ E] (Θ : Set E) (hΘc : Convex ℝ Θ) (hΘk : IsCompact Θ)
    (F : Measure E) [IsProbabilityMeasure F] (hF : F Θᶜ = 0) (u : E → ℝ)
    (hus : UpperSemicontinuousOn u Θ) (hu01 : ∀ x ∈ Θ, u x ∈ Icc (0 : ℝ) 1)
    (K : ℕ) (hK : 1 ≤ K) :
    ∃ π : Scheme E K, ∀ π' : Scheme E K, expUtil F u π' ≤ expUtil F u π := by
  set M : Scheme E K → (Fin K → ℝ × E) :=
    fun π => fun s : Fin K => (sigProb F π s, ∫ θ, π.sig s θ • θ ∂F) with hM
  have hR : IsCompact (Set.range M) := moments_isCompact Θ hΘk F hF K
  set f : (Fin K → ℝ × E) → ℝ :=
    fun y => ∑ s ∈ Finset.univ, (fun (s : Fin K) (y : Fin K → ℝ × E) =>
      (y s).1 * u ((y s).1⁻¹ • (y s).2)) s y with hf
  have hS : ∀ π s, M π s ∈ goodSet Θ := by
    intro π s
    refine ⟨sigProb_nonneg F π s, fun hp => ?_⟩
    exact postMean_mem Θ hΘc hΘk F hF π s hp
  have husc : UpperSemicontinuousOn f (Set.range M) := by
    intro y0 hy0
    refine upperSemicontinuousWithinAt_sum (fun s _ => ?_)
    obtain ⟨π0, rfl⟩ := hy0
    have hh := h_usc Θ u hus hu01 (M π0 s) (hS π0 s)
    intro c hc
    have ht : Tendsto (fun y : Fin K → ℝ × E => y s) (𝓝[Set.range M] (M π0))
        (𝓝[goodSet Θ] (M π0 s)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨((continuous_apply s).tendsto _).mono_left
        nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with y hy
      obtain ⟨π, rfl⟩ := hy
      exact hS π s
    exact ht.eventually (hh c hc)
  obtain ⟨y, ⟨π, rfl⟩, hmax⟩ := husc.exists_isMaxOn ⟨M (constScheme K hK), Set.mem_range_self _⟩ hR
  refine ⟨π, fun π' => ?_⟩
  have := hmax (Set.mem_range_self π')
  exact this

end CORHelp

open CORHelp in
theorem solution (m : ℕ) (hm : 1 ≤ m) (F : Measure (Fin m → ℝ))
    (hF : IsContinuousPrior (cube m) F) (u : (Fin m → ℝ) → ℝ) (hu : IsUtility (cube m) u)
    (K : ℕ) (hK : 1 ≤ K) :
    ∃ π : Scheme (Fin m → ℝ) K, expUtil F u π = OPT F u K ∧ IsPooling (m + 1) (cube m) F π := by
  haveI := hF.1.isProbability
  have hcc : Convex ℝ (cube m) := convex_Icc _ _
  have hck : IsCompact (cube m) := isCompact_Icc
  obtain ⟨π, hπ⟩ := exists_max (cube m) hcc hck F hF.1.null_compl u hu.usc hu.mem_Icc K hK
  obtain ⟨π', hpool, hmean, hw⟩ := pooling_improvement (cube m) hcc hck F hF.1.null_compl hF.2.1 π
    (fun s => u (postMean F π s))
  have hfr : Module.finrank ℝ (Fin m → ℝ) = m := Module.finrank_fin_fun ℝ
  rw [hfr] at hpool
  have h1 : expUtil F u π ≤ expUtil F u π' := expUtil_le_of_improve F u π π' hmean hw
  have hbdd : BddAbove (Set.range fun p : Scheme (Fin m → ℝ) K => expUtil F u p) :=
    ⟨expUtil F u π, by rintro _ ⟨p, rfl⟩; exact hπ p⟩
  have hopt : OPT F u K = expUtil F u π := by
    haveI : Nonempty (Scheme (Fin m → ℝ) K) := ⟨π⟩
    unfold OPT
    exact le_antisymm (ciSup_le hπ) (le_ciSup hbdd π)
  exact ⟨π', le_antisymm (hopt ▸ hπ π') (hopt ▸ h1), hpool⟩
