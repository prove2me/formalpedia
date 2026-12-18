-- Prove2me | solution 1 for DynThreshRD.static_rd_marginal_policy_effect
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:07:45.441325+00:00
-- url     : https://prove2.me/submissions/b2059087-f83f-466b-a696-60332d5a10f5

import Definitions.hex_a2.hex_41.Def_DynThreshRD_StaticRD
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Analysis.Real.Cardinality
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
namespace L1DAux
open scoped Pointwise
noncomputable def bas : Module.Basis (Module.Basis.ofVectorSpaceIndex ℚ ℝ) ℚ ℝ :=
  Module.Basis.ofVectorSpace ℚ ℝ
noncomputable def i0 : Module.Basis.ofVectorSpaceIndex ℚ ℝ := Classical.choice bas.index_nonempty
noncomputable def ell : ℝ →ₗ[ℚ] ℚ := bas.coord i0
noncomputable def x0 : ℝ := bas i0
lemma ell_x0 : ell x0 = 1 := by simp [ell, x0]
lemma exists_ker : ∃ k : ℝ, k ≠ 0 ∧ ell k = 0 := by
  by_contra h
  push Not at h
  have hinj : Function.Injective ell := by
    intro x y hxy
    by_contra hne
    have := h (x - y) (sub_ne_zero.2 hne)
    rw [map_sub, hxy, sub_self] at this
    exact this rfl
  have : Countable ℝ := hinj.countable
  exact not_countable this
lemma small_shift (ε : ℝ) (hε : 0 < ε) : ∃ s : ℝ, |s| < ε ∧ ell s = 1 := by
  obtain ⟨k, hk, hk0⟩ := exists_ker
  have hka : 0 < |k| := abs_pos.2 hk
  have hd : 0 < ε / |k| := div_pos hε hka
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show -x0 / k - ε / |k| < -x0 / k + ε / |k| by linarith)
  refine ⟨x0 + (q : ℝ) * k, ?_, ?_⟩
  · have h1 : x0 + (q : ℝ) * k = k * ((q : ℝ) - (-x0 / k)) := by field_simp; ring
    rw [h1, abs_mul]
    have h2 : |(q : ℝ) - (-x0 / k)| < ε / |k| := abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
    calc |k| * |(q : ℝ) - (-x0 / k)| < |k| * (ε / |k|) := mul_lt_mul_of_pos_left h2 hka
      _ = ε := by field_simp
  · have : ell ((q : ℝ) * k) = 0 := by
      rw [← Rat.smul_def, map_smul, hk0, smul_zero]
    rw [map_add, this, ell_x0, add_zero]
def W : Set ℝ := {x | Even ⌊ell x⌋}
lemma W_shift (x s : ℝ) (hs : ell s = 1) : x - s ∈ W ↔ x ∉ W := by
  simp only [W, Set.mem_ofPred_eq, map_sub, hs, Int.floor_sub_one, Int.even_sub_one]
lemma null_of_ae_subset (V : Set ℝ) (hV : ∀ ε > 0, ∃ s : ℝ, |s| < ε ∧ ∀ x, x ∈ V → x - s ∉ V)
    (S : Set ℝ) (hS : MeasurableSet S) (h : ∀ᵐ z ∂(volume : Measure ℝ), z ∈ S → z ∈ V) :
    volume S = 0 := by
  by_contra hne
  set N := toMeasurable volume {z | ¬ (z ∈ S → z ∈ V)} with hNdef
  have hN0 : volume N = 0 := by rw [hNdef, measure_toMeasurable]; exact ae_iff.1 h
  have hS' : MeasurableSet (S \ N) := hS.diff (measurableSet_toMeasurable _ _)
  have hpos : 0 < volume (S \ N) := by
    rw [measure_sdiff_null hN0]; exact pos_iff_ne_zero.2 hne
  have hsub : S \ N ⊆ V := by
    intro z hz
    by_contra hzV
    exact hz.2 (subset_toMeasurable _ _ (show ¬ (z ∈ S → z ∈ V) from fun h => hzV (h hz.1)))
  have hnhds := MeasureTheory.Measure.sub_mem_nhds_zero_of_addHaar_pos volume (S \ N) hS' hpos
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hnhds
  obtain ⟨s, hs, hsV⟩ := hV ε hε
  have hmem : s ∈ (S \ N) - (S \ N) := hball (by simpa [Real.dist_eq] using hs)
  obtain ⟨a, ha, b, hb, hab⟩ := hmem
  have h3 : a - s = b := by rw [← hab]; ring
  exact hsV a (hsub ha) (h3 ▸ hsub hb)
lemma hW : ∀ ε > 0, ∃ s : ℝ, |s| < ε ∧ ∀ x, x ∈ W → x - s ∉ W := by
  intro ε hε
  obtain ⟨s, hs, h1⟩ := small_shift ε hε
  exact ⟨s, hs, fun x hx => by rw [W_shift x s h1]; exact not_not.2 hx⟩
lemma hWc : ∀ ε > 0, ∃ s : ℝ, |s| < ε ∧ ∀ x, x ∈ Wᶜ → x - s ∉ Wᶜ := by
  intro ε hε
  obtain ⟨s, hs, h1⟩ := small_shift ε hε
  exact ⟨s, hs, fun x hx => by simpa [W_shift x s h1] using hx⟩
open Classical in
noncomputable def mu0 (z : ℝ) : ℝ := if z ∈ W then 1 + z else 1
lemma mu0_zero : mu0 0 = 1 := by unfold mu0; split_ifs <;> simp
lemma mu0_cont : ContinuousAt mu0 0 := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε, hε, fun x hx => ?_⟩
  rw [mu0_zero, Real.dist_eq]
  rw [Real.dist_eq, sub_zero] at hx
  unfold mu0
  split_ifs
  · simpa using hx
  · simpa using hε
lemma not_aesm (g : ℝ → ℝ) (hg : Measurable g) (hgpos : ∀ z, 0 < g z) (B : Set ℝ)
    (hB : MeasurableSet B) (hBpos : volume B ≠ 0) :
    ¬ AEStronglyMeasurable (fun z => mu0 z * g z) (volume.restrict B) := by
  intro hm
  have h1 : AEMeasurable mu0 (volume.restrict B) := by
    have := hm.aemeasurable.div hg.aemeasurable
    refine this.congr (Eventually.of_forall fun z => ?_)
    simp [(hgpos z).ne']
  obtain ⟨k, hk, hke⟩ := h1
  have hM : MeasurableSet {z | k z ≠ 1} := (hk (measurableSet_singleton 1)).compl
  have hae : ∀ᵐ z ∂(volume : Measure ℝ), z ∈ B → mu0 z = k z := (ae_restrict_iff' hB).1 hke
  have hz0' : ({0}ᶜ : Set ℝ) ∈ ae (volume : Measure ℝ) := compl_mem_ae_iff.2 (measure_singleton 0)
  have hz0 : ∀ᵐ z ∂(volume : Measure ℝ), z ≠ 0 := by
    filter_upwards [hz0'] with z hz using hz
  have h1 : volume (B ∩ {z | k z ≠ 1}) = 0 :=
    null_of_ae_subset W hW _ (hB.inter hM) (by
      filter_upwards [hae, hz0] with z hz _ hzBM
      have hk1 : k z ≠ 1 := hzBM.2
      rw [← hz hzBM.1] at hk1
      unfold mu0 at hk1
      split_ifs at hk1 with hW'
      · exact hW'
      · exact absurd rfl hk1)
  have h2 : volume (B \ {z | k z ≠ 1}) = 0 :=
    null_of_ae_subset Wᶜ hWc _ (hB.diff hM) (by
      filter_upwards [hae, hz0] with z hz hz0 hzBM
      have hk1 : k z = 1 := not_not.1 hzBM.2
      rw [← hz hzBM.1] at hk1
      unfold mu0 at hk1
      split_ifs at hk1 with hW'
      · exfalso; apply hz0; linarith
      · exact hW')
  apply hBpos
  rw [← measure_inter_add_sdiff B hM, h1, h2, add_zero]
noncomputable def emb (z : ℝ) : ℝ × ℝ × ℝ := (0, 0, z)
lemma emb_meas : Measurable emb := measurable_const.prodMk (measurable_const.prodMk measurable_id)
noncomputable def nu : Measure (ℝ × ℝ × ℝ) := (gaussianReal 0 1).map emb
instance nu_prob : IsProbabilityMeasure nu := Measure.isProbabilityMeasure_map emb_meas.aemeasurable
noncomputable def fd : ℝ → ℝ := gaussianPDFReal 0 1
lemma fd_pos (z : ℝ) : 0 < fd z := gaussianPDFReal_pos 0 1 z one_ne_zero
lemma fd_cont : ContinuousAt fd 0 := by
  unfold fd
  rw [gaussianPDFReal_def]
  exact (by fun_prop : Continuous _).continuousAt
lemma potY_meas (a : Bool) : Measurable (DynThreshRD.potY a) := by
  cases a
  · exact measurable_fst
  · exact measurable_snd.fst
lemma potY_ae (a : Bool) : ∀ᵐ p ∂nu, DynThreshRD.potY a p = 0 := by
  unfold nu
  rw [ae_map_iff emb_meas.aemeasurable (measurableSet_eq_fun (potY_meas a) measurable_const)]
  exact Eventually.of_forall fun z => by cases a <;> simp [DynThreshRD.potY, emb]
lemma sv_zero (c' : ℝ) : DynThreshRD.staticValue nu c' = 0 := by
  unfold DynThreshRD.staticValue
  apply integral_eq_zero_of_ae
  filter_upwards [potY_ae true, potY_ae false] with p h1 h2
  by_cases hc : c' ≤ DynThreshRD.runZ p <;> simp [hc, h1, h2]
lemma lhs_zero (a : Bool) (B : Set ℝ) :
    ∫ p in DynThreshRD.runZ ⁻¹' B, DynThreshRD.potY a p ∂nu = 0 := by
  apply integral_eq_zero_of_ae
  exact ae_restrict_of_ae (potY_ae a)
lemma potY_int (a : Bool) : Integrable (DynThreshRD.potY a) nu :=
  (integrable_zero _ _ nu).congr (by filter_upwards [potY_ae a] with p h; simp [h])
lemma hZ : DynThreshRD.IsZDensity nu fd := by
  refine ⟨fun z => gaussianPDFReal_nonneg 0 1 z, ?_⟩
  unfold nu
  rw [Measure.map_map (show Measurable DynThreshRD.runZ from measurable_snd.snd) emb_meas]
  have : DynThreshRD.runZ ∘ emb = id := rfl
  rw [this, Measure.map_id, gaussianReal_of_var_ne_zero _ one_ne_zero]
  rfl
lemma hmu1 : DynThreshRD.IsCondResponse nu fd true (fun _ => 0) :=
  ⟨potY_int true, fun B _ => by rw [lhs_zero]; simp⟩
lemma hmu0 : DynThreshRD.IsCondResponse nu fd false mu0 := by
  refine ⟨potY_int false, fun B hB => ?_⟩
  rw [lhs_zero]
  by_cases hB0 : volume B = 0
  · rw [Measure.restrict_eq_zero.2 hB0, integral_zero_measure]
  · rw [integral_non_aestronglyMeasurable
      (not_aesm fd (measurable_gaussianPDFReal 0 1) fd_pos B hB hB0)]
end L1DAux
open DynThreshRD L1DAux
theorem solution : ¬ (∀ (ν : Measure (ℝ × ℝ × ℝ)) [IsProbabilityMeasure ν]
    (f μ0 μ1 : ℝ → ℝ) (c : ℝ)
    (hf : IsZDensity ν f) (hfc : ContinuousAt f c) (hfpos : 0 < f c)
    (hμ0 : IsCondResponse ν f false μ0) (hμ1 : IsCondResponse ν f true μ1)
    (hμ0c : ContinuousAt μ0 c) (hμ1c : ContinuousAt μ1 c),
    HasDerivAt (staticValue ν) (-(μ1 c - μ0 c) * f c) c ∧
    HasDerivAt (staticTreatRate ν) (-f c) c ∧
    staticTauRD c μ0 μ1 = deriv (staticValue ν) c / deriv (staticTreatRate ν) c ∧
    deriv (staticTreatRate ν) c = -f c) := by
  intro H
  have h := (H nu fd mu0 (fun _ => 0) 0 hZ fd_cont (fd_pos 0) hmu0 hmu1 mu0_cont
    continuousAt_const).1
  have hsv : staticValue nu = fun _ => 0 := funext sv_zero
  rw [hsv] at h
  have h2 := h.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  rw [mu0_zero] at h2
  have hp := fd_pos 0
  linarith
