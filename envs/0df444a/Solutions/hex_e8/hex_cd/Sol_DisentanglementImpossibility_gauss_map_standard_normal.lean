-- Prove2me | solution 1 for DisentanglementImpossibility.gauss_map_standard_normal
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:53:12.220415+00:00
-- url     : https://prove2.me/submissions/dc39f682-6fc2-4c8f-8699-f2c77f7da100

import Mathlib
import Definitions.hex_16.hex_19.Def_DisentanglementImpossibility_Basic

open MeasureTheory ProbabilityTheory

namespace DisentanglementImpossibility

theorem _root_.solution {d : ℕ} (μ : Fin d → Measure ℝ) (hμ : IsFactorizedDensity μ) :
    Set.BijOn (gaussMap (d := d)) (Set.univ.pi fun _ => Set.Ioo 0 1) Set.univ ∧
    (∀ x ∈ Set.Ioo (0 : ℝ) 1, deriv stdNormalQuantile x ≠ 0) ∧
    (latentLaw μ).map (fun u => gaussMap (cdfMap μ u)) = stdGaussian d := by
  classical
  have pdf := integrable_gaussianPDFReal 0 1
  have rep (x : ℝ) : stdNormalCdf x = ∫ t in Set.Iic x, gaussianPDFReal 0 1 t := by
    rw [stdNormalCdf, cdf_eq_real, Measure.real, gaussianReal_apply_eq_integral 0 one_ne_zero,
      ENNReal.toReal_ofReal (integral_nonneg fun t => gaussianPDFReal_nonneg _ _ t)]
  have hd (x : ℝ) : HasDerivAt stdNormalCdf (gaussianPDFReal 0 1 x) x := by
    have e : stdNormalCdf = fun y => stdNormalCdf 0 + ∫ t in (0 : ℝ)..y, gaussianPDFReal 0 1 t := by
      funext y
      rw [rep y, rep 0, ← intervalIntegral.integral_Iic_sub_Iic pdf.integrableOn pdf.integrableOn]
      abel
    rw [e]
    apply HasDerivAt.const_add
    apply intervalIntegral.integral_hasDerivAt_right pdf.intervalIntegrable
    · exact (stronglyMeasurable_gaussianPDFReal _ _).stronglyMeasurableAtFilter
    · unfold gaussianPDFReal
      fun_prop
  have mono : StrictMono stdNormalCdf := strictMono_of_deriv_pos fun x =>
    (hd x).deriv ▸ gaussianPDFReal_pos _ _ _ one_ne_zero
  have inv (x : ℝ) : stdNormalQuantile (stdNormalCdf x) = x := by
    unfold stdNormalQuantile quantile
    change sInf {t | stdNormalCdf x ≤ stdNormalCdf t} = x
    simp only [mono.le_iff_le]
    exact csInf_Ici
  have interior (x : ℝ) : stdNormalCdf x ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨(cdf_nonneg _ (x-1)).trans_lt (mono (by linarith : x-1 < x)),
      (mono (by linarith : x < x+1)).trans_le (cdf_le_one _ (x+1))⟩
  have onto (w : ℝ) (hw : w ∈ Set.Ioo (0 : ℝ) 1) : ∃ x, stdNormalCdf x = w := by
    obtain ⟨a, ha⟩ := ((tendsto_cdf_atBot (gaussianReal 0 1)).eventually_lt_const hw.1).exists
    obtain ⟨b, hb⟩ := ((tendsto_cdf_atTop (gaussianReal 0 1)).eventually_const_lt hw.2).exists
    exact intermediate_value_univ a b (continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt)
      ⟨ha.le, hb.le⟩
  refine ⟨⟨fun _ _ => Set.mem_univ _, ?_, ?_⟩, ?_, ?_⟩
  · intro x hx y hy h
    funext i
    obtain ⟨a, ha⟩ := onto _ (hx i (Set.mem_univ i))
    obtain ⟨b, hb⟩ := onto _ (hy i (Set.mem_univ i))
    have eq := congrFun h i
    change stdNormalQuantile (x i) = stdNormalQuantile (y i) at eq
    rw [← ha, ← hb, inv, inv] at eq
    exact ha.symm.trans ((congrArg stdNormalCdf eq).trans hb)
  · intro y _
    exact ⟨fun i => stdNormalCdf (y i), fun i _ => interior _, funext fun i => inv _⟩
  · intro w hw
    have hr {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) : stdNormalCdf (stdNormalQuantile z) = z := by
      obtain ⟨x,rfl⟩ := onto z hz
      rw [inv]
    have hlocal : ∀ᶠ z in nhds w, stdNormalCdf (stdNormalQuantile z) = z :=
      Filter.Eventually.mono (isOpen_Ioo.mem_nhds hw) (fun z hz => hr hz)
    have hc : ContinuousAt stdNormalQuantile w := by
      apply tendsto_order.mpr
      constructor
      · intro b hb
        have h := mono hb
        rw [hr hw] at h
        filter_upwards [lt_mem_nhds h, hlocal] with z hz he
        exact mono.lt_iff_lt.mp (by rwa [he])
      · intro b hb
        have h := mono hb
        rw [hr hw] at h
        filter_upwards [gt_mem_nhds h, hlocal] with z hz he
        exact mono.lt_iff_lt.mp (by rwa [he])
    have hp := (gaussianPDFReal_pos 0 1 (stdNormalQuantile w) one_ne_zero).ne'
    exact ((HasDerivAt.of_local_left_inverse hc (hd _) hp hlocal).deriv).trans_ne (inv_ne_zero hp)
  ·
    let U := volume.restrict (Set.Icc (0 : ℝ) 1)
    have pit (ν : Measure ℝ) [IsProbabilityMeasure ν] (hac : ν ≪ volume) :
        MeasurePreserving (cdf ν) ν U := by
      have primitive (x : ℝ) :
          cdf ν x = cdf ν 0 + ∫ t in (0 : ℝ)..x, (ν.rnDeriv volume t).toReal := by
        have hf : Integrable (fun t => (ν.rnDeriv volume t).toReal) volume :=
          Measure.integrable_toReal_rnDeriv
        rw [← intervalIntegral.integral_Iic_sub_Iic hf.integrableOn hf.integrableOn,
          Measure.setIntegral_toReal_rnDeriv hac, Measure.setIntegral_toReal_rnDeriv hac,
          cdf_eq_real, cdf_eq_real]
        ring
      refine ⟨(monotone_cdf ν).measurable, ?_⟩
      apply Measure.ext_of_Iic
      intro t
      rw [Measure.map_apply (monotone_cdf _).measurable measurableSet_Iic,
        show U = volume.restrict (Set.Icc (0 : ℝ) 1) from rfl, Measure.restrict_apply measurableSet_Iic]
      let F : ℝ → ℝ := cdf ν
      change ν (F ⁻¹' Set.Iic t) = _
      have hf : Integrable (fun t => (ν.rnDeriv volume t).toReal) volume :=
        Measure.integrable_toReal_rnDeriv
      have hc : Continuous F := by
        rw [show F = _ from funext (primitive)]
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
      obtain ⟨b, hb⟩ := ((tendsto_cdf_atTop ν).eventually_const_lt (lt_of_not_ge ht)).exists
      have hbd : BddAbove S := ⟨b, fun x hx => le_of_not_gt fun h =>
        (not_lt_of_ge (show F x ≤ t from hx)) (hb.trans_le (hm h.le))⟩
      rcases S.eq_empty_or_nonempty with he | hn
      · have hnpos : t ≤ 0 := by
          by_contra! hp
          obtain ⟨a, ha⟩ := ((tendsto_cdf_atBot ν).eventually_lt_const hp).exists
          have haS : a ∈ S := ha.le
          simpa [he] using haS
        change ν S = _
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
      change ν S = _
      rw [hs, ← ofReal_cdf, ← heq]
    have monoQ (ν : Measure ℝ) : Monotone (fun w : Set.Ioo (0 : ℝ) 1 => quantile ν w) := by
      intro w v hwv
      obtain ⟨a, ha⟩ := ((tendsto_cdf_atBot ν).eventually_lt_const w.property.1).exists
      obtain ⟨b, hb⟩ := ((tendsto_cdf_atTop ν).eventually_const_lt v.property.2).exists
      apply csInf_le_csInf
      · exact ⟨a, fun x hx => le_of_not_gt fun h => ha.not_ge ((show (w : ℝ) ≤ cdf ν x from hx).trans ((monotone_cdf ν) h.le))⟩
      · exact ⟨b, hb.le⟩
      · exact fun x hx => (show (w : ℝ) ≤ v from hwv).trans hx
    have measurableQ (ν : Measure ℝ) : Measurable (quantile ν) := by
      apply measurable_of_restrict_of_restrict_compl measurableSet_Ioo (monoQ ν).measurable
      let S := (Set.Ioo (0 : ℝ) 1)ᶜ
      have e : S.domRestrict (quantile ν) = fun x => if x.val ≤ 0 then sInf (Set.univ : Set ℝ)
          else if x.val = 1 then quantile ν 1 else sInf (∅ : Set ℝ) := by
        funext x
        change quantile ν x.val = _
        split_ifs with hl he
        · unfold quantile
          congr 1
          exact Set.eq_univ_of_forall fun t => hl.trans (cdf_nonneg ν t)
        · rw [he]
        · unfold quantile
          congr 1
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro t ht
          have hv := x.property
          change ¬ (0 < x.val ∧ x.val < 1) at hv
          exact he (le_antisymm (ht.trans (cdf_le_one ν t)) (le_of_not_gt fun h => hv ⟨lt_of_not_ge hl,h⟩))
      rw [e]
      exact Measurable.ite (measurableSet_le measurable_subtype_coe measurable_const) measurable_const
        (Measurable.ite (measurableSet_eq_fun measurable_subtype_coe measurable_const) measurable_const measurable_const)
    have qlaw (ν : Measure ℝ) [IsProbabilityMeasure ν] : MeasurePreserving (quantile ν) U ν := by
      have inv (v x : ℝ) (hv : v ∈ Set.Ioo (0:ℝ) 1) : quantile ν v ≤ x ↔ v ≤ cdf ν x := by
        let S := {y : ℝ | v ≤ cdf ν y}
        obtain ⟨lo,hlo⟩ := ((tendsto_cdf_atBot ν).eventually (gt_mem_nhds hv.1)).exists
        obtain ⟨hi,hhi⟩ := ((tendsto_cdf_atTop ν).eventually (lt_mem_nhds hv.2)).exists
        have hne : S.Nonempty := ⟨hi, hhi.le⟩
        have hbdd : BddBelow S := ⟨lo, fun y hy => by
          by_contra! hh
          exact (not_le_of_gt hlo) (hy.trans ((monotone_cdf ν) hh.le))⟩
        have hlim : v ≤ cdf ν (sInf S) := by
          apply le_of_tendsto_of_tendsto tendsto_const_nhds
            (((cdf ν).right_continuous (sInf S)).mono Set.Ioi_subset_Ici_self : ContinuousWithinAt _ _ _)
          filter_upwards [self_mem_nhdsWithin] with y hy
          obtain ⟨z,hz,hzy⟩ := (csInf_lt_iff hbdd hne).mp (show sInf S < y from hy)
          exact hz.trans ((monotone_cdf ν) hzy.le)
        unfold quantile
        exact ⟨fun h => hlim.trans ((monotone_cdf ν) h), fun h => csInf_le hbdd (show x ∈ S from h)⟩
      have interior : ∀ᵐ v ∂U, v ∈ Set.Ioo (0:ℝ) 1 := by
        rw [show U = volume.restrict (Set.Icc (0 : ℝ) 1) from rfl, ← restrict_Ioo_eq_restrict_Icc]
        exact ae_restrict_mem measurableSet_Ioo
      haveI : IsProbabilityMeasure U := ⟨by simp [U, Real.volume_Icc]⟩
      have result : MeasurePreserving (quantile ν) U ν := by
        refine ⟨(measurableQ ν), Measure.ext_of_Iic _ _ fun x => ?_⟩
        rw [Measure.map_apply (measurableQ ν) measurableSet_Iic]
        have heq : (quantile ν) ⁻¹' Set.Iic x =ᵐ[U] Set.Iic (cdf ν x) := by
          filter_upwards [interior] with v hv using propext (inv v x hv)
        rw [measure_congr heq, show U = volume.restrict (Set.Icc (0 : ℝ) 1) from rfl, Measure.restrict_apply measurableSet_Iic]
        have he : Set.Iic (cdf ν x) ∩ Set.Icc (0:ℝ) 1 = Set.Icc 0 (cdf ν x) := by
          ext v
          simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
          constructor <;> intro h <;> grind [cdf_le_one ν x]
        rw [he, Real.volume_Icc, sub_zero, ofReal_cdf]
      exact result
    letI : ∀ i, IsProbabilityMeasure (μ i) := fun i => (hμ i).1
    have toG := measurePreserving_pi μ (fun _ => gaussianReal 0 1)
      (fun i => (qlaw (gaussianReal 0 1)).comp (pit (μ i) (hμ i).2))
    exact toG.map_eq

end DisentanglementImpossibility
