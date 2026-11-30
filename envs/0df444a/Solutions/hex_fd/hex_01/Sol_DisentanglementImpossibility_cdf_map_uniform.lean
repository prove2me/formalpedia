-- Prove2me | solution 1 for DisentanglementImpossibility.cdf_map_uniform
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:52:26.826394+00:00
-- url     : https://prove2.me/submissions/1110f333-5e4b-4212-bfe1-2d31a1e777cf

import Mathlib
import Definitions.hex_16.hex_19.Def_DisentanglementImpossibility_Basic

open MeasureTheory ProbabilityTheory

namespace DisentanglementImpossibility

theorem _root_.solution {d : ℕ} (μ : Fin d → Measure ℝ) (hμ : IsFactorizedDensity μ) :
    (latentLaw μ).map (cdfMap μ) = uniformCube d ∧
    (∀ i, ∀ᵐ v ∂(latentLaw μ), deriv (fun t => cdf (μ i) t) (v i) ≠ 0) ∧
    (∀ i j, i ≠ j → ∀ v, partialDeriv (cdfMap μ) i j v = 0) ∧
    ((∀ i, (μ i).support.OrdConnected) → Set.InjOn (cdfMap μ) (latentLaw μ).support) := by
  classical
  letI : ∀ i, IsProbabilityMeasure (μ i) := fun i => (hμ i).1
  have off : ∀ i j, i ≠ j → ∀ v, partialDeriv (cdfMap μ) i j v = 0 := by
    intro i j hij v
    simp [partialDeriv, cdfMap, Function.update_of_ne hij]
  have strict (i : Fin d) (hc : (μ i).support.OrdConnected) {x y : ℝ}
      (hx : x ∈ (μ i).support) (hy : y ∈ (μ i).support) (hxy : x < y) :
      cdf (μ i) x < cdf (μ i) y := by
    obtain ⟨m, hxm, hmy⟩ := exists_between hxy
    have hm := hc.out hx hy (show m ∈ Set.Icc x y from ⟨hxm.le, hmy.le⟩)
    have hp := (Measure.mem_support_iff_forall _).mp hm (Set.Ioo x y)
      (isOpen_Ioo.mem_nhds ⟨hxm, hmy⟩)
    have hq := hp.trans_le (measure_mono (Set.Ioo_subset_Ioc_self : Set.Ioo x y ⊆ Set.Ioc x y))
    rw [← measure_cdf (μ i), StieltjesFunction.measure_Ioc] at hq
    exact sub_pos.mp (ENNReal.ofReal_pos.mp hq)
  have primitive (i : Fin d) (x : ℝ) :
      cdf (μ i) x = cdf (μ i) 0 + ∫ t in (0 : ℝ)..x, ((μ i).rnDeriv volume t).toReal := by
    have hf : Integrable (fun t => ((μ i).rnDeriv volume t).toReal) volume :=
      Measure.integrable_toReal_rnDeriv
    rw [← intervalIntegral.integral_Iic_sub_Iic hf.integrableOn hf.integrableOn,
      Measure.setIntegral_toReal_rnDeriv (hμ i).2, Measure.setIntegral_toReal_rnDeriv (hμ i).2,
      cdf_eq_real, cdf_eq_real]
    ring
  refine ⟨?_, ?_, off, ?_⟩
  · unfold latentLaw uniformCube cdfMap
    rw [Measure.pi_map_pi (fun i => (monotone_cdf (μ i)).measurable.aemeasurable)]
    congr 1
    funext i
    apply Measure.ext_of_Iic
    intro t
    rw [Measure.map_apply (monotone_cdf _).measurable measurableSet_Iic,
      Measure.restrict_apply measurableSet_Iic]
    let F : ℝ → ℝ := cdf (μ i)
    change (μ i) (F ⁻¹' Set.Iic t) = _
    have hf : Integrable (fun t => ((μ i).rnDeriv volume t).toReal) volume :=
      Measure.integrable_toReal_rnDeriv
    have hc : Continuous F := by
      rw [show F = _ from funext (primitive i)]
      exact continuous_const.add (intervalIntegral.continuous_primitive (fun _ _ => hf.intervalIntegrable) 0)
    have hm : Monotone F := monotone_cdf _
    rw [show Set.Iic t ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 (min t 1) by
      ext x
      simp [and_left_comm, and_comm, and_assoc], Real.volume_Icc, sub_zero]
    by_cases ht : 1 ≤ t
    · rw [min_eq_right ht, show F ⁻¹' Set.Iic t = Set.univ from
          Set.eq_univ_of_forall (fun x => (cdf_le_one _ x).trans ht)]
      simp
    rw [min_eq_left (le_of_not_ge ht)]
    let S := F ⁻¹' Set.Iic t
    obtain ⟨b, hb⟩ := ((tendsto_cdf_atTop (μ i)).eventually_const_lt (lt_of_not_ge ht)).exists
    have hbd : BddAbove S := ⟨b, fun x hx => le_of_not_gt fun h =>
      (not_lt_of_ge (show F x ≤ t from hx)) (hb.trans_le (hm h.le))⟩
    rcases S.eq_empty_or_nonempty with he | hn
    · have hnpos : t ≤ 0 := by
        by_contra! hp
        obtain ⟨a, ha⟩ := ((tendsto_cdf_atBot (μ i)).eventually_lt_const hp).exists
        have haS : a ∈ S := ha.le
        simpa [he] using haS
      change μ i S = _
      simp [he, hnpos]
    have hmax : sSup S ∈ S := (isLUB_csSup hn hbd).mem_of_isClosed hn (isClosed_Iic.preimage hc)
    have hs : S = Set.Iic (sSup S) := Set.ext fun x =>
      ⟨fun hx => le_csSup hbd hx, fun hx => (hm hx).trans hmax⟩
    have heq : F (sSup S) = t := by
      apply le_antisymm hmax
      by_contra! h
      have hnhood := hc.continuousAt.eventually_lt_const h
      have hright : ∀ᶠ x in nhdsWithin (sSup S) (Set.Ioi (sSup S)), sSup S < x := self_mem_nhdsWithin
      have hevent : ∀ᶠ x in nhdsWithin (sSup S) (Set.Ioi (sSup S)), F x < t :=
        nhdsWithin_le_nhds hnhood
      obtain ⟨x, hlt, hx⟩ := (Filter.Eventually.and hright hevent).exists
      exact hlt.not_ge (le_csSup hbd (show x ∈ S from hx.le))
    change μ i S = _
    rw [hs, ← ofReal_cdf, ← heq]

  · intro i
    apply (measurePreserving_eval μ i).quasiMeasurePreserving.ae (p := fun x => deriv (fun t => cdf (μ i) t) x ≠ 0)
    have hf : Integrable (fun t => ((μ i).rnDeriv volume t).toReal) volume :=
      Measure.integrable_toReal_rnDeriv
    filter_upwards [(hμ i).2.ae_le (LocallyIntegrable.ae_hasDerivAt_integral hf.locallyIntegrable),
      (hμ i).2.ae_le (Measure.rnDeriv_lt_top (μ i) volume), Measure.rnDeriv_pos (hμ i).2]
      with x hx hfin hpos
    rw [show (fun t => cdf (μ i) t) = _ from funext (primitive i),
      ((hx 0).const_add _).deriv]
    exact (ENNReal.toReal_pos hpos.ne' hfin.ne).ne'
  · intro hc v hv w hw he
    have coord {v : Fin d → ℝ} (hv : v ∈ (latentLaw μ).support) (i : Fin d) :
        v i ∈ (μ i).support := by
      apply (Measure.mem_support_iff_forall _).mpr
      intro s hs
      obtain ⟨U, hUs, hU, hxU⟩ := mem_nhds_iff.mp hs
      apply lt_of_lt_of_le _ (measure_mono hUs)
      rw [← (measurePreserving_eval μ i).measure_preimage hU.measurableSet.nullMeasurableSet]
      exact (Measure.mem_support_iff_forall _).mp hv _ ((hU.preimage (continuous_apply i)).mem_nhds hxU)
    funext i
    exact (show StrictMonoOn (cdf (μ i)) (μ i).support from fun _ hx _ hy h => strict i (hc i) hx hy h).injOn
      (coord hv i) (coord hw i) (congrFun he i)

end DisentanglementImpossibility
