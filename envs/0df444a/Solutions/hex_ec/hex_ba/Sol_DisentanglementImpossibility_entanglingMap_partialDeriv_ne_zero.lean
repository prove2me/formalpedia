-- Prove2me | solution 1 for DisentanglementImpossibility.entanglingMap_partialDeriv_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:53:22.179491+00:00
-- url     : https://prove2.me/submissions/b2f49e09-cdce-4b7e-83ab-059cd3718d14

import Mathlib
import Definitions.hex_16.hex_19.Def_DisentanglementImpossibility_Basic

open MeasureTheory ProbabilityTheory

namespace DisentanglementImpossibility

theorem _root_.solution {d : ℕ} (μ : Fin d → Measure ℝ)
    (hμ : IsFactorizedDensity μ) (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : A ∈ Matrix.orthogonalGroup (Fin d) ℝ) (hA0 : ∀ i j, A i j ≠ 0) :
    ∀ i j, ∀ᵐ u ∂(latentLaw μ), partialDeriv (entanglingMap μ A) i j u ≠ 0 := by
  classical
  have rotation :
      (stdGaussian d).map (fun x => A.mulVec x) = stdGaussian d := by
    set G := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)) with hG
    have hP : stdGaussian d = G.map (WithLp.ofLp) := by
      rw [hG, ← ProbabilityTheory.map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
      have : (WithLp.ofLp ∘ WithLp.toLp 2 : (Fin d → ℝ) → (Fin d → ℝ)) = id := by
        funext x; rfl
      rw [this, Measure.map_id]
      rfl
    have hu : Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A ∈
        unitary (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
      Unitary.map_mem (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)) hA
    set f := Unitary.linearIsometryEquiv ⟨_, hu⟩ with hf
    have hfx : ∀ x, WithLp.ofLp (f x) = A.mulVec (WithLp.ofLp x) := fun x => rfl
    have hcomp : (fun x => A.mulVec x) ∘ (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)) =
        WithLp.ofLp ∘ f := by
      funext x; simp only [Function.comp_apply, hfx]
    rw [hP, Measure.map_map (by fun_prop) (by fun_prop), hcomp,
      ← Measure.map_map (by fun_prop) f.continuous.measurable, ProbabilityTheory.stdGaussian_map]
  let U := volume.restrict (Set.Icc (0 : ℝ) 1)
  have primitive (ν : Measure ℝ) [IsProbabilityMeasure ν] (hac : ν ≪ volume) (x : ℝ) :
      cdf ν x = cdf ν 0 + ∫ t in (0 : ℝ)..x, (ν.rnDeriv volume t).toReal := by
    have hf : Integrable (fun t => (ν.rnDeriv volume t).toReal) volume :=
      Measure.integrable_toReal_rnDeriv
    rw [← intervalIntegral.integral_Iic_sub_Iic hf.integrableOn hf.integrableOn,
      Measure.setIntegral_toReal_rnDeriv hac, Measure.setIntegral_toReal_rnDeriv hac,
      cdf_eq_real, cdf_eq_real]
    ring
  have pit (ν : Measure ℝ) [IsProbabilityMeasure ν] (hac : ν ≪ volume) :
      MeasurePreserving (cdf ν) ν U := by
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
      rw [show F = _ from funext (primitive ν hac)]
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
  have inv (ν : Measure ℝ) (v x : ℝ) (hv : v ∈ Set.Ioo (0:ℝ) 1) : quantile ν v ≤ x ↔ v ≤ cdf ν x := by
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
  have qlaw (ν : Measure ℝ) [IsProbabilityMeasure ν] : MeasurePreserving (quantile ν) U ν := by
    have interior : ∀ᵐ v ∂U, v ∈ Set.Ioo (0:ℝ) 1 := by
      rw [show U = volume.restrict (Set.Icc (0 : ℝ) 1) from rfl, ← restrict_Ioo_eq_restrict_Icc]
      exact ae_restrict_mem measurableSet_Ioo
    haveI : IsProbabilityMeasure U := ⟨by simp [U, Real.volume_Icc]⟩
    have result : MeasurePreserving (quantile ν) U ν := by
      refine ⟨(measurableQ ν), Measure.ext_of_Iic _ _ fun x => ?_⟩
      rw [Measure.map_apply (measurableQ ν) measurableSet_Iic]
      have heq : (quantile ν) ⁻¹' Set.Iic x =ᵐ[U] Set.Iic (cdf ν x) := by
        filter_upwards [interior] with v hv using propext (inv ν v x hv)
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
  have goodF (ν : Measure ℝ) [IsProbabilityMeasure ν] (hac : ν ≪ volume) :
      ∀ᵐ x ∂ν, ∃ r : ℝ, HasDerivAt (cdf ν) r x ∧ r ≠ 0 := by
    have hf : Integrable (fun t => (ν.rnDeriv volume t).toReal) volume := Measure.integrable_toReal_rnDeriv
    filter_upwards [hac.ae_le (LocallyIntegrable.ae_hasDerivAt_integral hf.locallyIntegrable),
      hac.ae_le (Measure.rnDeriv_lt_top ν volume), Measure.rnDeriv_pos hac] with x hx hfin hp
    refine ⟨_, ?_, (ENNReal.toReal_pos hp.ne' hfin.ne).ne'⟩
    rw [show ⇑(cdf ν) = _ from funext (primitive ν hac)]
    exact (hx 0).const_add _
  have goodQ (ν : Measure ℝ) [IsProbabilityMeasure ν] (hac : ν ≪ volume) :
      ∀ᵐ w ∂U, ∃ s : ℝ, HasDerivAt (quantile ν) s w ∧ s ≠ 0 := by
    have hf : Integrable (fun t => (ν.rnDeriv volume t).toReal) volume := Measure.integrable_toReal_rnDeriv
    have hc : Continuous (cdf ν) := by
      rw [show ⇑(cdf ν) = _ from funext (primitive ν hac)]
      exact continuous_const.add (hf.continuous_primitive 0)
    have identity (w : ℝ) (hw : w ∈ Set.Ioo (0 : ℝ) 1) : cdf ν (quantile ν w) = w := by
      apply le_antisymm _ ((inv ν w _ hw).mp le_rfl)
      by_contra! h
      have hleft : ∀ᶠ x in nhdsWithin (quantile ν w) (Set.Iio (quantile ν w)), x < quantile ν w := self_mem_nhdsWithin
      have hmore : ∀ᶠ x in nhdsWithin (quantile ν w) (Set.Iio (quantile ν w)), w < cdf ν x :=
        nhdsWithin_le_nhds (hc.continuousAt.eventually_const_lt h)
      obtain ⟨x,hx,hv⟩ := (Filter.Eventually.and hleft hmore).exists
      exact hx.not_ge ((inv ν w x hw).mpr hv.le)
    have mon : MonotoneOn (quantile ν) (Set.Ioo (0 : ℝ) 1) :=
      fun a ha b hb hab => monoQ ν (a := ⟨a,ha⟩) (b := ⟨b,hb⟩) hab
    have hU : U = volume.restrict (Set.Ioo (0 : ℝ) 1) := restrict_Ioo_eq_restrict_Icc.symm
    have hF := (qlaw ν).quasiMeasurePreserving.ae (goodF ν hac)
    rw [hU] at hF ⊢
    filter_upwards [mon.ae_differentiableWithinAt measurableSet_Ioo, hF,
      ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with w hw hfw hmem
    obtain ⟨r,hr,_⟩ := hfw
    have hq := (hw.differentiableAt (isOpen_Ioo.mem_nhds hmem)).hasDerivAt
    refine ⟨_,hq,?_⟩
    have eq : (cdf ν ∘ quantile ν) =ᶠ[nhds w] id :=
      Filter.Eventually.mono (isOpen_Ioo.mem_nhds hmem) fun z hz => identity z hz
    have e := (hr.comp w hq).deriv.symm.trans eq.deriv_eq
    rw [deriv_id] at e
    intro h
    simp [h] at e
  have transportDeriv (ν ρ : Measure ℝ) [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
      (hν : ν ≪ volume) (hρ : ρ ≪ volume) :
      ∀ᵐ x ∂ν, ∃ r : ℝ, HasDerivAt (fun t => quantile ρ (cdf ν t)) r x ∧ r ≠ 0 := by
    filter_upwards [goodF ν hν, (pit ν hν).quasiMeasurePreserving.ae (goodQ ρ hρ)] with x hx hy
    obtain ⟨r,hr,hr0⟩ := hx
    obtain ⟨s,hs,hs0⟩ := hy
    exact ⟨_,hs.comp x hr,mul_ne_zero hs0 hr0⟩
  intro i j
  let g (k : Fin d) (x : ℝ) := stdNormalQuantile (cdf (μ k) x)
  have row (u : Fin d → ℝ) {r : ℝ} (hr : HasDerivAt (g j) r (u j)) :
      HasDerivAt (fun t => (A.mulVec (gaussMap (cdfMap μ (Function.update u j t)))) i)
        (A i j * r) (u j) := by
    let a (k : Fin d) := if k = j then A i j * r else 0
    have hk (k : Fin d) : HasDerivAt (fun t => A i k * g k (Function.update u j t k)) (a k) (u j) := by
      by_cases h : k = j
      · subst k
        simpa [a] using hr.const_mul (A i j)
      · simp only [Function.update_of_ne h, a, if_neg h]
        exact hasDerivAt_const _ _
    have h := HasDerivAt.fun_sum (u := Finset.univ) (fun k _ => hk k)
    simpa [a, Matrix.mulVec, dotProduct, gaussMap, cdfMap, g] using h
  have chain (u : Fin d → ℝ) (r s : ℝ) (hr : HasDerivAt (g j) r (u j))
      (hs : HasDerivAt (fun y => quantile (μ i) (stdNormalCdf y)) s
        ((A.mulVec (gaussMap (cdfMap μ u))) i))
      (hr0 : r ≠ 0) (hs0 : s ≠ 0) : partialDeriv (entanglingMap μ A) i j u ≠ 0 := by
    have hrow := row u hr
    have hs' : HasDerivAt (fun y => quantile (μ i) (stdNormalCdf y)) s
        ((A.mulVec (gaussMap (cdfMap μ (Function.update u j (u j))))) i) := by simpa using hs
    exact (hs'.comp (u j) hrow).deriv.trans_ne (mul_ne_zero hs0 (mul_ne_zero (hA0 i j) hr0))
  have rot : MeasurePreserving A.mulVec (stdGaussian d) (stdGaussian d) := ⟨by fun_prop, rotation⟩
  have pre := (measurePreserving_eval μ j).quasiMeasurePreserving.ae
    (transportDeriv (μ j) (gaussianReal 0 1) (hμ j).2 (gaussianReal_absolutelyContinuous 0 one_ne_zero))
  have post := ((measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) i).comp
    (rot.comp toG)).quasiMeasurePreserving.ae
    (transportDeriv (gaussianReal 0 1) (μ i) (gaussianReal_absolutelyContinuous 0 one_ne_zero) (hμ i).2)
  filter_upwards [pre, post] with u hu hv
  obtain ⟨r, hr, hr0⟩ := hu
  obtain ⟨s, hs, hs0⟩ := hv
  exact chain u r s hr hs hr0 hs0

end DisentanglementImpossibility
