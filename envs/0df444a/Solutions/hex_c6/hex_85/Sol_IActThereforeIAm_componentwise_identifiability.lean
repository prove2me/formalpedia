-- Prove2me | solution 1 for IActThereforeIAm.componentwise_identifiability
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T19:42:18.479261+00:00
-- url     : https://prove2.me/submissions/89f603f3-0f61-4d7d-a5ee-e71a0d085bad

import Mathlib
import Definitions.hex_a4.hex_61.Def_IActThereforeIAm_Basic

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff

namespace IActThereforeIAm

theorem _root_.solution {d : ℕ} {A X Θ : Type*}
    [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
    (M : LatentSCM d A) (hM : M.IsValid) (hsupp : M.prev.IsOpenPosMeasure)
    (dens : Fin d → (Fin d → ℝ) → A → ℝ → ℝ) (hdens : HasTransitionDensities M dens)
    (hreg : IsRegularDensity dens) (hvar : ActionVariability dens)
    (g : (Fin d → ℝ) → X) (hg : ObsRegular g)
    (lam : ℝ) (hlam : 1 < lam) (model : Θ → (Fin d → ℝ) × A → (Fin d → ℝ) → ℝ)
    (hmodel : ∀ φ, IsRegularFactorizedModel (model φ))
    (h : X → Fin d → ℝ) (hsmooth : ContDiff ℝ ∞ h) (φ : Θ)
    (hmin : IsGlobalMin M g lam model h φ)
    (hattain : ((objective M g lam h (model φ) : ℝ) : EReal) = -((latentInfo M : ℝ≥0∞) : EReal)) :
    ∃ π : Equiv.Perm (Fin d), ∃ ρ : Fin d → ℝ → ℝ, (∀ i, Function.Injective (ρ i)) ∧
      ∀ s : Fin d → ℝ, h (g s) = fun i => ρ i (s (π i)) := by
  classical
  have hspan (s s' : Fin d → ℝ) : ∃ acts : Fin (2*d+1) → A,
      Submodule.span ℝ (Set.range (fun l : Fin (2*d) =>
        scoreVec dens s s' (acts l.succ) - scoreVec dens s s' (acts 0))) = ⊤ := by
    obtain ⟨acts, hi⟩ := hvar s s'
    exact ⟨acts, hi.span_eq_top_of_card_eq_finrank' (by simp; omega)⟩
  let v := fun y => h (g y)
  have hr : ContDiff ℝ ∞ v := hsmooth.comp hg.1
  have hdr := hr.differentiable (by decide)
  have hUniEnt : reprLaw M g h = volume.restrict (unitCube d) ∧ diffEntropy (reprLaw M g h) = 0 := by
    classical
    have hadm := hmin.1
    have en_le (x : ℝ) (hx : 0 ≤ x) : Real.negMulLog x ≤ 1 - x := by
      rcases hx.eq_or_lt with rfl | hx
      · simp
      · have h := Real.log_le_sub_one_of_pos (inv_pos.2 hx)
        rw [Real.log_inv] at h
        have : x * (-Real.log x) ≤ x * (x⁻¹ - 1) := mul_le_mul_of_nonneg_left h hx.le
        rw [mul_sub, mul_inv_cancel₀ hx.ne'] at this
        unfold Real.negMulLog; linarith
  
    have en_eq (x : ℝ) (hx : 0 ≤ x) (h : Real.negMulLog x = 1 - x) : x = 1 := by
      rcases hx.eq_or_lt with rfl | hx
      · simp at h
      · by_contra hne
        have h1 := Real.log_lt_sub_one_of_pos (inv_pos.2 hx) (by simpa using hne)
        rw [Real.log_inv] at h1
        have : x * (-Real.log x) < x * (x⁻¹ - 1) := mul_lt_mul_of_pos_left h1 hx
        rw [mul_sub, mul_inv_cancel₀ hx.ne'] at this
        unfold Real.negMulLog at h; linarith
  
    have en_meas (d : ℕ) : MeasurableSet (unitCube d) := by
      unfold unitCube; exact MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  
    have en_vol (d : ℕ) : volume (unitCube d) = 1 := by
      unfold unitCube; rw [Real.volume_pi_Ioo]; simp
  
    have en_cube (d : ℕ) :
        ((volume : Measure (Fin d → ℝ)).restrict (unitCube d)) ≪ volume ∧
        (fun z => Real.negMulLog
          (((volume : Measure (Fin d → ℝ)).restrict (unitCube d)).rnDeriv volume z).toReal)
          =ᵐ[volume] 0 := by
      refine ⟨Measure.absolutelyContinuous_of_le Measure.restrict_le_self, ?_⟩
      filter_upwards [Measure.rnDeriv_restrict_self (volume : Measure (Fin d → ℝ)) (en_meas d)]
        with z hz
      rw [hz]
      by_cases hzC : z ∈ unitCube d <;> simp [Set.indicator, hzC]
  
    have entropy_cube {d : ℕ} (μ : MeasureTheory.Measure (Fin d → ℝ)) [MeasureTheory.IsProbabilityMeasure μ]
        (hμ : μ (unitCube d)ᶜ = 0) :
        diffEntropy μ ≤ 0 ∧ (diffEntropy μ = 0 ↔ μ = MeasureTheory.volume.restrict (unitCube d)) := by
      classical
      have hC : MeasurableSet (unitCube d) := en_meas d
      have hvC : volume (unitCube d) = 1 := en_vol d
      obtain ⟨hνac, hνz⟩ := en_cube d
      have hνint : Integrable (fun z => Real.negMulLog
          (((volume : Measure (Fin d → ℝ)).restrict (unitCube d)).rnDeriv volume z).toReal) volume :=
        (integrable_zero _ _ _).congr hνz.symm
      have hν0 : diffEntropy ((volume : Measure (Fin d → ℝ)).restrict (unitCube d)) = 0 := by
        unfold diffEntropy; rw [if_pos ⟨hνac, hνint⟩, integral_congr_ae hνz]; simp
      by_cases hcond : μ ≪ volume ∧
          Integrable (fun z => Real.negMulLog (μ.rnDeriv volume z).toReal) volume
      swap
      · have hb : diffEntropy μ = ⊥ := by unfold diffEntropy; rw [if_neg hcond]
        refine ⟨by rw [hb]; exact bot_le, ?_⟩
        rw [hb]; constructor
        · intro h; exact absurd h EReal.bot_ne_zero
        · intro h; subst h; exact absurd ⟨hνac, hνint⟩ hcond
      obtain ⟨hac, hint⟩ := hcond
      have hE : diffEntropy μ = ((∫ z, Real.negMulLog (μ.rnDeriv volume z).toReal : ℝ) : EReal) := by
        unfold diffEntropy; rw [if_pos ⟨hac, hint⟩]
      have hoff : ∀ᵐ z ∂(volume : Measure (Fin d → ℝ)), z ∈ (unitCube d)ᶜ → μ.rnDeriv volume z = 0 := by
        have h1 : ∫⁻ z in (unitCube d)ᶜ, μ.rnDeriv volume z ∂volume = 0 := by
          rw [Measure.setLIntegral_rnDeriv hac]; exact hμ
        rw [lintegral_eq_zero_iff (Measure.measurable_rnDeriv _ _)] at h1
        exact (ae_restrict_iff' hC.compl).1 h1
      have hfin := Measure.rnDeriv_lt_top μ (volume : Measure (Fin d → ℝ))
      set f : (Fin d → ℝ) → ℝ := fun z => (μ.rnDeriv volume z).toReal with hf
      have hf0 : ∀ z, 0 ≤ f z := fun z => ENNReal.toReal_nonneg
      have hfi : Integrable f volume := Measure.integrable_toReal_rnDeriv
      set h : (Fin d → ℝ) → ℝ := fun z =>
        (unitCube d).indicator (fun z => 1 - f z) z - Real.negMulLog (f z) with hh
      have hh0 : 0 ≤ᵐ[volume] h := by
        filter_upwards [hoff] with z hz
        by_cases hzC : z ∈ unitCube d
        · simp only [hh, Pi.zero_apply, Set.indicator_of_mem hzC]
          linarith [en_le _ (hf0 z)]
        · have : f z = 0 := by simp [hf, hz hzC]
          simp [hh, Set.indicator, hzC, this]
      have hc1 : IntegrableOn (fun _ => (1:ℝ)) (unitCube d) volume :=
        integrableOn_const (by rw [hvC]; exact ENNReal.one_ne_top)
      have hion : IntegrableOn (fun z => 1 - f z) (unitCube d) volume := hc1.sub hfi.integrableOn
      have hhi : Integrable h volume := (hion.integrable_indicator hC).sub hint
      have hμC : μ (unitCube d) = 1 := (prob_compl_eq_zero_iff hC).1 hμ
      have hint_h : ∫ z, h z = - ∫ z, Real.negMulLog (f z) := by
        simp only [hh]
        rw [integral_sub (hion.integrable_indicator hC) hint, integral_indicator hC,
          integral_sub hc1 hfi.integrableOn,
          setIntegral_const, Measure.setIntegral_toReal_rnDeriv hac]
        simp [Measure.real, hvC, hμC]
        rfl
      have hEle : ∫ z, Real.negMulLog (f z) ≤ 0 := by
        have := integral_nonneg_of_ae hh0; linarith
      refine ⟨by rw [hE]; exact_mod_cast hEle, ?_⟩
      constructor
      · intro h0
        rw [hE] at h0
        have h0' : ∫ z, Real.negMulLog (f z) = 0 := by exact_mod_cast h0
        have hz : h =ᵐ[volume] 0 := (integral_eq_zero_iff_of_nonneg_ae hh0 hhi).1 (by linarith)
        have hrn : μ.rnDeriv volume =ᵐ[volume] (unitCube d).indicator 1 := by
          filter_upwards [hz, hoff, hfin] with z h1 h2 h3
          by_cases hzC : z ∈ unitCube d
          · simp only [hh, Pi.zero_apply, Set.indicator_of_mem hzC] at h1
            have hf1 : f z = 1 := en_eq _ (hf0 z) (by linarith)
            rw [Set.indicator_of_mem hzC]
            simp only [hf] at hf1
            simpa using (ENNReal.toReal_eq_one_iff _).1 hf1
          · rw [h2 hzC]; simp [Set.indicator, hzC]
        rw [← Measure.withDensity_rnDeriv_eq μ volume hac, withDensity_congr_ae hrn,
          withDensity_indicator_one hC]
      · intro h1
        rw [h1]; exact hν0
    haveI := hM.1
    haveI := hM.2.1
    have hm : Measurable (fun x : ((Fin d → ℝ) × A) × (Fin d → ℝ) =>
        (x.1, fun i => M.mech i x.1.1 x.1.2 (x.2 i))) :=
      measurable_fst.prodMk (measurable_pi_lambda _ fun i =>
        (hM.2.2.1 i).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))
    haveI : IsProbabilityMeasure M.jointLaw := Measure.isProbabilityMeasure_map hm.aemeasurable
    have hmz : Measurable (fun w : ((Fin d → ℝ) × A) × (Fin d → ℝ) => h (g w.2)) := (hadm.1.comp hg.1.continuous.measurable).comp (measurable_snd (α := (Fin d → ℝ) × A))
    haveI : IsProbabilityMeasure (reprLaw M g h) := Measure.isProbabilityMeasure_map hmz.aemeasurable
    have hc : reprLaw M g h (unitCube d)ᶜ = 0 := by
      rw [reprLaw, Measure.map_apply hmz (en_meas d).compl]
      have he : (fun w : ((Fin d → ℝ) × A) × (Fin d → ℝ) => h (g w.2)) ⁻¹' (unitCube d)ᶜ = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro w hw
        exact hw (fun i _ => hadm.2.1 _ i)
      rw [he, measure_empty]
    obtain ⟨hEnt, hUni⟩ := entropy_cube _ hc
    suffices hz : diffEntropy (reprLaw M g h) = 0 from ⟨hUni.mp hz, hz⟩
    show diffEntropy (reprLaw M g h) = 0
    suffices hone : -((latentInfo M : ℝ≥0∞) : EReal) ≤
        ((objective M g 1 h (model φ) : ℝ) : EReal) by
      rw [← hattain, EReal.coe_le_coe_iff] at hone
      unfold objective at hone
      have hval := EReal.toReal_nonpos hEnt
      have hz : (diffEntropy (reprLaw M g h)).toReal = 0 := by
        by_contra hn
        have := mul_pos (sub_pos.mpr hlam) (neg_pos.mpr (lt_of_le_of_ne hval hn))
        nlinarith
      rw [← EReal.coe_toReal (ne_top_of_le_ne_top (by simp) hEnt) hadm.2.2.2.2.2, hz]
      rfl
    let f := fun s : Fin d → ℝ => h (g s)
    let q := fun c : (Fin d → ℝ) × A => (f c.1, c.2)
    have hf : Measurable f := hadm.1.comp hg.1.continuous.measurable
    have hq : Measurable q := (hf.comp measurable_fst).prodMk measurable_snd
    have hdp : reprInfo M g h ≤ latentInfo M := by
      let P := M.jointLaw
      change InformationTheory.klDiv (P.map (fun w => (f w.2, q w.1)))
          ((P.map (fun w => f w.2)).prod (P.map (fun w => q w.1))) ≤ _
      have hJ : P.map (fun w => (f w.2, q w.1)) = (P.map Prod.swap).map (Prod.map f q) := by
        rw [Measure.map_map (hf.prodMap hq) measurable_swap]; rfl
      have hR : (P.map (fun w => f w.2)).prod (P.map (fun w => q w.1)) =
          ((P.map Prod.snd).prod (P.map Prod.fst)).map (Prod.map f q) := by
        rw [← Measure.map_prod_map _ _ hf hq, Measure.map_map hf measurable_snd,
          Measure.map_map hq measurable_fst]; rfl
      rw [hJ, hR]
      exact InformationTheory.klDiv_map_le _ _ (hf.prodMap hq)
    by_cases hInf : latentInfo M = ⊤
    · simp [hInf]
    have hrep : reprInfo M g h ≠ ⊤ := ne_top_of_le_ne_top hInf hdp
    have hgap := ENNReal.toReal_mono hInf hdp
    suffices hb : -(reprInfo M g h).toReal ≤ objective M g 1 h (model φ) by
      rw [← EReal.coe_ennreal_toReal hInf, ← EReal.coe_neg, EReal.coe_le_coe_iff]
      exact le_trans (neg_le_neg hgap) hb
    let p := model φ
    let Z := reprLaw M g h
    let T := fun w : ((Fin d → ℝ) × A) × (Fin d → ℝ) => (f w.2, q w.1)
    have hT : Measurable T := (hf.comp measurable_snd).prodMk (hq.comp measurable_fst)
    let C := M.jointLaw.map (fun w => q w.1)
    let J := M.jointLaw.map T
    let S := Z.prod C
    let R := (volume : Measure (Fin d → ℝ)).prod C
    let u := fun x : (Fin d → ℝ) × ((Fin d → ℝ) × A) => p x.2 x.1
    let Q := R.withDensity (fun x => ENNReal.ofReal (u x))
    change IsAdmissible M g h p at hadm
    obtain ⟨_, _, hp, hpos, hlog, hfinite⟩ := hadm
    have hu : Measurable u := hp.1.comp measurable_swap
    haveI : IsProbabilityMeasure C := Measure.isProbabilityMeasure_map (hq.comp measurable_fst).aemeasurable
    haveI : IsProbabilityMeasure J := Measure.isProbabilityMeasure_map hT.aemeasurable
    haveI : IsProbabilityMeasure Z := ‹IsProbabilityMeasure (reprLaw M g h)›
    haveI : IsProbabilityMeasure S := inferInstanceAs (IsProbabilityMeasure (Z.prod C))
    haveI : SigmaFinite R := inferInstanceAs (SigmaFinite (volume.prod C : Measure ((Fin d → ℝ) × _)))
    have hzcond : Z ≪ volume ∧ Integrable (fun z => Real.negMulLog (Z.rnDeriv volume z).toReal) volume := by
      by_contra hn
      exact hfinite (by change diffEntropy Z = ⊥; simp [diffEntropy, hn])
    have hS : S = R.withDensity (fun x => Z.rnDeriv volume x.1) := by
      change Z.prod C = _
      conv_lhs => rw [← Measure.withDensity_rnDeriv_eq _ _ hzcond.1]
      exact prod_withDensity_left (Measure.measurable_rnDeriv _ _)
    have hSR : S ≪ R := hS ▸ withDensity_absolutelyContinuous _ _
    change InformationTheory.klDiv J S ≠ ⊤ at hrep
    obtain ⟨hJS, hiJS⟩ := InformationTheory.klDiv_ne_top_iff.mp hrep
    have hJR := hJS.trans hSR
    have hposJ : ∀ᵐ x ∂J, 0 < u x := (ae_map_iff hT.aemeasurable (hu measurableSet_Ioi)).2 hpos
    have hJQ : J ≪ Q := by
      apply Measure.ae_le_iff_absolutelyContinuous.mp
      intro s hs
      filter_upwards [hJR.ae_le ((ae_withDensity_iff hu.ennreal_ofReal).1 hs), hposJ] with x hx hxpos
      exact hx (ENNReal.ofReal_ne_zero_iff.mpr hxpos)
    have hn (c) : ∫⁻ z, ENNReal.ofReal (p c z) = 1 := by
      have hi : Integrable (p c) := by
        by_contra hn
        simpa [integral_undef hn] using hp.2.2 c
      rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (hp.2.1 c)), hp.2.2 c]
      simp
    haveI : IsProbabilityMeasure Q := by
      constructor
      change R.withDensity _ Set.univ = 1
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      change (∫⁻ x, ENNReal.ofReal (u x) ∂volume.prod C) = 1
      rw [lintegral_prod_symm' _ hu.ennreal_ofReal]
      simp [u, hn]
    have chain (B : Measure ((Fin d → ℝ) × ((Fin d → ℝ) × A))) [IsProbabilityMeasure B]
        (hJB : J ≪ B) (hBR : B ≪ R) :
        (fun x => llr J B x + llr B R x) =ᵐ[J] llr J R := by
      filter_upwards [hJR.ae_le (Measure.rnDeriv_mul_rnDeriv (κ := R) hJB),
        Measure.rnDeriv_pos hJB, hJB.ae_le (Measure.rnDeriv_ne_top J B),
        hJB.ae_le (Measure.rnDeriv_pos hBR), hJR.ae_le (Measure.rnDeriv_ne_top B R)] with x he h1 h2 h3 h4
      change J.rnDeriv B x * B.rnDeriv R x = J.rnDeriv R x at he
      simp only [llr, ← he, ENNReal.toReal_mul, Real.log_mul (ENNReal.toReal_pos h1.ne' h2).ne'
        (ENNReal.toReal_pos h3.ne' h4).ne']
    have hsRN : S.rnDeriv R =ᵐ[R] fun x => Z.rnDeriv volume x.1 := by
      rw [hS]; exact Measure.rnDeriv_withDensity _ ((Measure.measurable_rnDeriv _ _).comp measurable_fst)
    have hqRN : Q.rnDeriv R =ᵐ[R] fun x => ENNReal.ofReal (u x) :=
      Measure.rnDeriv_withDensity _ hu.ennreal_ofReal
    have heq : llr J Q =ᵐ[J] fun x => llr J S x + llr Z volume x.1 - Real.log (u x) := by
      filter_upwards [chain S hJS hSR, chain Q hJQ (withDensity_absolutelyContinuous _ _),
        hJR.ae_le hsRN, hJR.ae_le hqRN, hposJ] with x hs hq' hrs hrq hx
      change llr J S x + Real.log (S.rnDeriv R x).toReal = _ at hs
      change llr J Q x + Real.log (Q.rnDeriv R x).toReal = _ at hq'
      rw [hrs] at hs
      rw [hrq, ENNReal.toReal_ofReal hx.le] at hq'
      unfold llr at *
      linarith
    have hZint : Integrable (llr Z volume) Z := by
      apply (integrable_rnDeriv_mul_log_iff hzcond.1).mp
      simpa [Real.negMulLog, neg_mul] using hzcond.2.neg
    have hfst : J.map Prod.fst = Z := by
      dsimp [J]; rw [Measure.map_map measurable_fst hT]; rfl
    have hiZ : Integrable (fun x => llr Z volume x.1) J := by
      have hi : Integrable (llr Z volume) (J.map Prod.fst) := by rw [hfst]; exact hZint
      exact hi.comp_measurable measurable_fst
    have hip : Integrable (fun x => Real.log (u x)) J :=
      (integrable_map_measure (hu.log.aestronglyMeasurable) hT.aemeasurable).2 hlog
    have hiQ := ((hiJS.add hiZ).sub hip).congr heq.symm
    have hnon := InformationTheory.integral_llr_add_sub_measure_univ_nonneg hJQ hiQ
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, add_sub_cancel_right] at hnon
    rw [integral_congr_ae heq, integral_sub (show Integrable (fun x => llr J S x + llr Z volume x.1) J from hiJS.add hiZ) hip, integral_add hiJS hiZ] at hnon
    have hzi : (∫ x, llr Z volume x.1 ∂J) = ∫ z, llr Z volume z ∂Z := by
      calc
        _ = ∫ z, llr Z volume z ∂(J.map Prod.fst) := (integral_map measurable_fst.aemeasurable (measurable_llr Z volume).aestronglyMeasurable).symm
        _ = _ := by rw [hfst]
    rw [hzi, ← integral_rnDeriv_mul_log hzcond.1] at hnon
    change -(InformationTheory.klDiv J S).toReal ≤ -(∫ w, Real.log (u (T w)) ∂M.jointLaw) - 1 * (diffEntropy Z).toReal
    rw [InformationTheory.toReal_klDiv_of_measure_eq hJS (by simp)]
    change _ ≤ - (∫ w, (fun x => Real.log (u x)) (T w) ∂M.jointLaw) - _
    rw [← integral_map hT.aemeasurable hu.log.aestronglyMeasurable]
    rw [diffEntropy, if_pos hzcond]
    simp only [EReal.toReal_coe, Real.negMulLog, neg_mul, integral_neg, one_mul]
    change - (∫ x, llr J S x ∂J) ≤ - (∫ x, Real.log (u x) ∂J) - - (∫ z, (Z.rnDeriv volume z).toReal * Real.log (Z.rnDeriv volume z).toReal)
    linarith
  obtain ⟨hunif,hEnt0⟩ := hUniEnt
  have hdet : ∀ y, (fderiv ℝ v y).det ≠ 0 := by
    classical
    let r := fun y => h (g y)
    have hr : ContDiff ℝ ∞ r := hsmooth.comp hg.1
    have hdr := hr.differentiable (by decide)
    haveI := hM.1
    haveI := hM.2.1
    let F := fun (c : (Fin d → ℝ) × A) (e : Fin d → ℝ) i => M.mech i c.1 c.2 (e i)
    have hm : Measurable (fun x : ((Fin d → ℝ) × A) × (Fin d → ℝ) => (x.1, F x.1 x.2)) :=
      measurable_fst.prodMk (measurable_pi_lambda _ fun i =>
        (hM.2.2.1 i).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))
    intro s
    obtain ⟨acts, _⟩ := hvar s s
    let c₀ : (Fin d → ℝ) × A := (s, acts 0)
    let k := fun i => dens i c₀.1 c₀.2 (s i) / 2
    have hk i : 0 < k i := half_pos ((hreg i).1 _ _ _)
    let G := ⋂ i, {x : ((Fin d → ℝ) × A) × ℝ | k i < dens i x.1.1 x.1.2 (s i + x.2)}
    have hG : IsOpen G := isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
      ((hreg i).2.2.comp (continuous_fst.prodMk (continuous_const.add continuous_snd)))
    have hg0 : (c₀, (0:ℝ)) ∈ G := by
      apply Set.mem_iInter.mpr
      intro i
      simpa [k] using half_lt_self ((hreg i).1 c₀.1 c₀.2 (s i))
    obtain ⟨U,W,hU,hW,hc,hw,hUW⟩ := isOpen_prod_iff.mp hG _ _ hg0
    let K := ∏ i, ENNReal.ofReal (k i)
    let C := K * M.prev U
    have hUpos := hU.measure_pos M.prev ⟨_,hc⟩
    have hKpos : 0 < K := pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => (ENNReal.ofReal_pos.mpr (hk i)).ne')
    have hCpos : 0 < C := ENNReal.mul_pos hKpos.ne' hUpos.ne'
    have hCfin : C ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top) (measure_ne_top _ _)
    let D := fun y => (fderiv ℝ r y).det
    change D s ≠ 0
    intro hd
    let b := C.toReal / 2
    have hb : 0 < b := half_pos (ENNReal.toReal_pos hCpos.ne' hCfin)
    have hbc : ENNReal.ofReal b < C := by
      rw [← ENNReal.ofReal_toReal hCfin]
      exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg hb.le |>.mpr (half_lt_self (ENNReal.toReal_pos hCpos.ne' hCfin))
    have hD : Continuous D := ContinuousLinearMap.continuous_det.comp (hr.continuous_fderiv (by decide))
    obtain ⟨δ,hδ,hδW⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hw)
    obtain ⟨ε,hε,hεD⟩ := Metric.mem_nhds_iff.mp
      ((isOpen_lt hD.abs continuous_const).mem_nhds (show |D s| < b by simpa [hd] using hb))
    let t := min δ ε / 2
    have ht : 0 < t := half_pos (lt_min hδ hε)
    have htδ : t < δ := (half_lt_self (lt_min hδ hε)).trans_le (min_le_left _ _)
    have htε : t < ε := (half_lt_self (lt_min hδ hε)).trans_le (min_le_right _ _)
    let B := Metric.closedBall s t
    have hB : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
    have hI : MeasurableSet (r '' B) := ((isCompact_closedBall s t).image hr.continuous).measurableSet
    have hlow (c : (Fin d → ℝ) × A) (hcU : c ∈ U) :
        K * volume B ≤ Measure.pi M.noise (F c ⁻¹' B) := by
      let f := fun i e => M.mech i c.1 c.2 e
      have hf i : Measurable (f i) := (hM.2.2.1 i).comp (measurable_const.prodMk measurable_id)
      haveI (i : Fin d) : IsProbabilityMeasure ((M.noise i).map (f i)) :=
        Measure.isProbabilityMeasure_map (hf i).aemeasurable
      have hmF : Measurable (F c) := measurable_pi_lambda _ fun i => (hf i).comp (measurable_pi_apply i)
      rw [← Measure.map_apply hmF hB]
      change _ ≤ ((Measure.pi M.noise).map (fun x i => f i (x i))) B
      rw [Measure.pi_map_pi (fun i => (hf i).aemeasurable), Measure.pi_closedBall _ _ ht.le,
        volume_pi_closedBall _ ht.le]
      unfold K
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_le_prod' 
      intro i _
      change _ ≤ ((M.noise i).map (fun e => M.mech i c.1 c.2 e)) _
      rw [hdens, withDensity_apply _ Metric.isClosed_closedBall.measurableSet]
      calc
        _ = ∫⁻ _ in Metric.closedBall (s i) t, ENNReal.ofReal (k i) ∂volume := by simp
        _ ≤ _ := by
          apply setLIntegral_mono' Metric.isClosed_closedBall.measurableSet
          intro u hu
          have hdiff : u - s i ∈ W := hδW (by simpa [Real.dist_eq] using
            (Metric.mem_closedBall.mp hu).trans_lt htδ)
          have hx := Set.mem_iInter.mp (hUW (show (c,u-s i) ∈ U ×ˢ W from ⟨hcU, hdiff⟩)) i
          apply ENNReal.ofReal_le_ofReal
          change k i < dens i c.1 c.2 (s i + (u-s i)) at hx
          simpa using hx.le
    let S := {x : ((Fin d → ℝ) × A) × (Fin d → ℝ) | F x.1 x.2 ∈ B}
    have hS : MeasurableSet S := (measurable_snd.comp hm) hB
    have hmass : C * volume B ≤ (M.prev.prod (Measure.pi M.noise)) S := by
      rw [Measure.prod_apply hS]
      calc
        _ = ∫⁻ _ in U, K * volume B ∂M.prev := by simp [C, mul_assoc, mul_comm, mul_left_comm]
        _ ≤ ∫⁻ c in U, Measure.pi M.noise (F c ⁻¹' B) ∂M.prev :=
          setLIntegral_mono' hU.measurableSet hlow
        _ ≤ _ := setLIntegral_le_lintegral U _
    have hbound : C * volume B ≤ volume (r '' B) := by
      apply hmass.trans
      calc
        _ ≤ reprLaw M g h (r '' B) := by
          have hmz : Measurable (fun w : ((Fin d → ℝ) × A) × (Fin d → ℝ) => h (g w.2)) := hr.continuous.measurable.comp measurable_snd
          rw [reprLaw, Measure.map_apply hmz hI,
            LatentSCM.jointLaw]
          change _ ≤ ((M.prev.prod (Measure.pi M.noise)).map (fun x => (x.1, F x.1 x.2))) _
          rw [Measure.map_apply hm (hmz hI)]
          exact measure_mono fun x hx => ⟨F x.1 x.2,hx,rfl⟩
        _ ≤ _ := by rw [hunif]; exact Measure.restrict_le_self _
    have hup := addHaar_image_le_lintegral_abs_det_fderiv volume hB
      (fun y (_ : y ∈ B) => (hdr y).hasFDerivAt.hasFDerivWithinAt)
    have hsmall : volume (r '' B) ≤ ENNReal.ofReal b * volume B := by
      apply hup.trans
      calc
        _ ≤ ∫⁻ _ in B, ENNReal.ofReal b ∂volume := by
          apply setLIntegral_mono' hB
          intro y hy
          exact ENNReal.ofReal_le_ofReal (show |D y| < b from hεD ((Metric.mem_closedBall.mp hy).trans_lt htε)).le
        _ = _ := by simp
    exact (not_lt_of_ge (hbound.trans hsmall)) (ENNReal.mul_lt_mul_left
      (Metric.measure_closedBall_pos volume s ht).ne' (isCompact_closedBall s t).measure_ne_top hbc)

  let pd := fun (f : (Fin d → ℝ) → ℝ) (j : Fin d) (x : Fin d → ℝ) =>
    fderiv ℝ f x (Pi.single j 1)
  suffices hrow : ∀ y i j k, j ≠ k →
      pd (fun z => v z i) j y * pd (fun z => v z i) k y = 0 by
    have hF_contDiff : ∀ i : Fin d, ContDiff ℝ 2 (fun y => v y i) := fun i =>
      (ContinuousLinearMap.proj (R := ℝ) i : (Fin d → ℝ) →L[ℝ] ℝ).contDiff.comp (hr.of_le (by decide))
    have hF_diff : ∀ i : Fin d, Differentiable ℝ (fun y => v y i) := fun i =>
      (hF_contDiff i).differentiable (by decide)
    have hcont_pd : ∀ i j : Fin d, Continuous (fun y => pd (fun y => v y i) j y) := by
      intro i j
      exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).continuous.comp
        ((hF_contDiff i).continuous_fderiv (by decide))
    have hw_sum : ∀ w : Fin d → ℝ, w = ∑ k : Fin d, w k • Pi.single k (1 : ℝ) := by
      intro w
      ext m
      rw [Finset.sum_apply]
      simp [Pi.single_apply]
    have hfderiv_sum : ∀ (i : Fin d) (y w : Fin d → ℝ),
        fderiv ℝ (fun y => v y i) y w = ∑ k : Fin d, w k * pd (fun y => v y i) k y := by
      intro i y w
      conv_lhs => rw [hw_sum w]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ContinuousLinearMap.map_smul, smul_eq_mul]
    have hfderiv_proj : ∀ (i : Fin d) (y w : Fin d → ℝ),
        fderiv ℝ (fun y => v y i) y w = fderiv ℝ v y w i := by
      intro i y w
      have h1 : HasFDerivAt (fun y => v y i)
          ((ContinuousLinearMap.proj (R := ℝ) i : (Fin d → ℝ) →L[ℝ] ℝ).comp (fderiv ℝ v y)) y :=
        (ContinuousLinearMap.proj (R := ℝ) i : (Fin d → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp y (hdr y).hasFDerivAt
      rw [h1.fderiv]
      rfl
    have hrow_nonempty : ∀ (y : Fin d → ℝ) (i : Fin d),
        ∃ j : Fin d, pd (fun y => v y i) j y ≠ 0 := by
      intro y i
      by_contra! hall
      let e := LinearMap.equivOfDetNeZero (fderiv ℝ v y).toLinearMap (hdet y)
      obtain ⟨w, hw⟩ := e.surjective (Pi.single i 1)
      have hw1 : fderiv ℝ v y w i = 1 := by
        change (fderiv ℝ v y) w = _ at hw
        rw [hw, Pi.single_eq_same]
      have hw0 : fderiv ℝ v y w i = 0 := by
        rw [← hfderiv_proj i y w, hfderiv_sum i y w]
        simp [hall]
      exact one_ne_zero (hw1.symm.trans hw0)
    have hcol_const : ∀ i : Fin d, ∃ j : Fin d, ∀ (y : Fin d → ℝ) (k : Fin d),
        k ≠ j → pd (fun y => v y i) k y = 0 := by
      intro i
      obtain ⟨j, hj0⟩ := hrow_nonempty 0 i
      refine ⟨j, fun y k hkj => ?_⟩
      let U : Set (Fin d → ℝ) := {z | pd (fun y => v y i) j z ≠ 0}
      let V : Set (Fin d → ℝ) := {z | ∃ m : Fin d, m ≠ j ∧ pd (fun y => v y i) m z ≠ 0}
      have hU_open : IsOpen U := isOpen_ne.preimage (hcont_pd i j)
      have hV_open : IsOpen V := by
        have hV_eq : V = ⋃ m : Fin d, ⋃ (_ : m ≠ j), {z | pd (fun y => v y i) m z ≠ 0} := by
          ext z
          simp [V]
        rw [hV_eq]
        exact isOpen_iUnion fun m => isOpen_iUnion fun _ => isOpen_ne.preimage (hcont_pd i m)
      have hUV_sub : (Set.univ : Set (Fin d → ℝ)) ⊆ U ∪ V := by
        intro z _
        obtain ⟨m, hm⟩ := hrow_nonempty z i
        by_cases hmj : m = j
        · left
          simpa [U, hmj] using hm
        · right
          exact ⟨m, hmj, hm⟩
      have hU_nonempty : (Set.univ ∩ U).Nonempty := ⟨0, Set.mem_univ 0, hj0⟩
      by_contra hky
      have hV_nonempty : (Set.univ ∩ V).Nonempty := ⟨y, Set.mem_univ y, ⟨k, hkj, hky⟩⟩
      obtain ⟨z, hz⟩ :=
        isPreconnected_univ U V hU_open hV_open hUV_sub hU_nonempty hV_nonempty
      rcases hz.2 with ⟨hzU, m, hmj, hzV⟩
      rcases mul_eq_zero.mp (hrow z i m j hmj) with hmz | hjz
      · exact hzV hmz
      · exact hzU hjz
    choose σ_fun hσ_fun using hcol_const
    let ν : Fin d → ℝ → ℝ := fun i t => v (Pi.single (σ_fun i) t) i
    have hν_eq : ∀ (y : Fin d → ℝ) (i : Fin d), v y i = ν i (y (σ_fun i)) := by
      intro y i
      let y' : Fin d → ℝ := Pi.single (σ_fun i) (y (σ_fun i))
      let delta : Fin d → ℝ := y - y'
      have hdj : delta (σ_fun i) = 0 := by
        simp [delta, y', Pi.single_eq_same]
      have hd_fderiv : ∀ z : Fin d → ℝ, fderiv ℝ (fun z => v z i) z delta = 0 := by
        intro z
        rw [hfderiv_sum i z delta]
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hk : k = σ_fun i
        · subst hk
          simp [hdj]
        · simp [hσ_fun i z k hk]
      let φ : ℝ → ℝ := fun t => v (y' + t • delta) i
      have hφ_deriv : ∀ t : ℝ, HasDerivAt φ 0 t := by
        intro t
        have hγ : HasDerivAt (fun t : ℝ => y' + t • delta) delta t := by
          simpa [one_smul] using ((hasDerivAt_id t).smul_const delta).const_add y'
        have hcomp := (hF_diff i (y' + t • delta)).hasFDerivAt.comp_hasDerivAt t hγ
        rw [hd_fderiv (y' + t • delta)] at hcomp
        exact hcomp
      have hφ_diff : Differentiable ℝ φ := fun t => (hφ_deriv t).differentiableAt
      have hφ_const := is_const_of_deriv_eq_zero hφ_diff (fun t => (hφ_deriv t).deriv) 1 0
      have hy'delta : y' + (1 : ℝ) • delta = y := by
        dsimp [delta]
        rw [one_smul]
        abel
      have hφ1 : φ 1 = v y i := by
        dsimp [φ]
        rw [hy'delta]
      have hφ0 : φ 0 = ν i (y (σ_fun i)) := by
        dsimp [φ, y', ν]
        rw [zero_smul, add_zero]
      exact hφ1.symm.trans (hφ_const.trans hφ0)
    have hσ_surj : Function.Surjective σ_fun := by
      intro j
      by_contra! hj
      have hz : fderiv ℝ v 0 (Pi.single j 1) = 0 := by
        ext i
        exact (hfderiv_proj i 0 _).symm.trans (hσ_fun i 0 j (hj i).symm)
      let e := LinearMap.equivOfDetNeZero (fderiv ℝ v 0).toLinearMap (hdet 0)
      have he : e (Pi.single j 1) = e 0 := hz.trans (map_zero e).symm
      simpa [Pi.single_eq_same] using congrFun (e.injective he) j
    let π := Equiv.ofBijective σ_fun ⟨Finite.injective_iff_surjective.mpr hσ_surj, hσ_surj⟩
    refine ⟨π, ν, fun i => ?_, fun s => funext (hν_eq s)⟩
    have hn (x : ℝ) : deriv (ν i) x ≠ 0 := by
      have ha := (hF_diff i (Pi.single (σ_fun i) x)).hasFDerivAt.comp_hasDerivAt x
        (hasDerivAt_single (σ_fun i) x)
      change deriv (ν i) x ≠ 0
      rw [show deriv (ν i) x = _ from ha.deriv]
      obtain ⟨j, hj⟩ := hrow_nonempty (Pi.single (σ_fun i) x) i
      by_cases he : j = σ_fun i
      · subst j
        exact hj
      · exact (hj (hσ_fun i _ j he)).elim
    have hc : Continuous (ν i) := continuous_iff_continuousAt.mpr fun x =>
      (differentiableAt_of_deriv_ne_zero (hn x)).continuousAt
    have hne {x y : ℝ} (hlt : x < y) : ν i x ≠ ν i y := by
      intro he
      obtain ⟨c, _, hc'⟩ := exists_deriv_eq_zero hlt hc.continuousOn he
      exact hn c hc'
    intro x y he
    exact le_antisymm (le_of_not_gt fun h => hne h he.symm) (le_of_not_gt fun h => hne h he)
  have hadm := hmin.1
  haveI := hM.1
  haveI := hM.2.1
  have hm : Measurable (fun x : ((Fin d → ℝ) × A) × (Fin d → ℝ) =>
      (x.1, fun i => M.mech i x.1.1 x.1.2 (x.2 i))) :=
    measurable_fst.prodMk (measurable_pi_lambda _ fun i =>
      (hM.2.2.1 i).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))
  haveI : IsProbabilityMeasure M.jointLaw := Measure.isProbabilityMeasure_map hm.aemeasurable
  let P := M.jointLaw.map Prod.swap
  let μ := M.jointLaw.map Prod.snd
  let C := M.jointLaw.map Prod.fst
  let R := μ.prod C
  let u := fun x : (Fin d → ℝ) × ((Fin d → ℝ) × A) => model φ (v x.2.1, x.2.2) (v x.1)
  have hv := hr.continuous.measurable
  have hp := hadm.2.2.1
  have hu : Measurable u := hp.1.comp (((hv.comp (measurable_fst.comp measurable_snd)).prodMk
    (measurable_snd.comp measurable_snd)).prodMk (hv.comp measurable_fst))
  haveI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
  haveI : IsProbabilityMeasure C := Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  haveI : IsProbabilityMeasure P := Measure.isProbabilityMeasure_map measurable_swap.aemeasurable
  haveI : IsProbabilityMeasure R := inferInstanceAs (IsProbabilityMeasure (μ.prod C))
  let Q := R.withDensity (fun x => ENNReal.ofReal (u x))
  have hμ : μ.map v = volume.restrict (unitCube d) := by
    rw [← hunif]
    unfold μ
    rw [Measure.map_map hv measurable_snd]
    rfl
  have hmass : Q Set.univ ≤ 1 := by
    rw [show Q = _ from rfl, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    change (∫⁻ x, ENNReal.ofReal (u x) ∂μ.prod C) ≤ 1
    rw [lintegral_prod_symm' _ hu.ennreal_ofReal]
    trans ∫⁻ _ : (Fin d → ℝ) × A, (1 : ℝ≥0∞) ∂C
    · apply lintegral_mono
      intro c
      let f := model φ (v c.1, c.2)
      have hf : Measurable f := hp.1.comp (measurable_const.prodMk measurable_id)
      change (∫⁻ s, ENNReal.ofReal (f (v s)) ∂μ) ≤ 1
      rw [← lintegral_map hf.ennreal_ofReal hv, hμ]
      apply (setLIntegral_le_lintegral _ _).trans
      have hi : Integrable f := by
        by_contra hn
        have hh : ∫ z, f z = 1 := hp.2.2 _
        simpa [integral_undef hn] using hh
      rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (hp.2.1 _)), hp.2.2]
      simp
    · simp
  haveI : IsFiniteMeasure Q := ⟨hmass.trans_lt ENNReal.one_lt_top⟩
  have hInf : latentInfo M ≠ ⊤ := by intro ht; simp [ht] at hattain
  have hKL : InformationTheory.klDiv P R ≠ ⊤ := hInf
  obtain ⟨hPR, hint⟩ := InformationTheory.klDiv_ne_top_iff.mp hKL
  have hpos : ∀ᵐ x ∂P, 0 < u x :=
    (ae_map_iff measurable_swap.aemeasurable (hu measurableSet_Ioi)).2 hadm.2.2.2.1
  have hPQ : P ≪ Q := by
    apply Measure.ae_le_iff_absolutelyContinuous.mp
    intro s hs
    filter_upwards [hPR.ae_le ((ae_withDensity_iff hu.ennreal_ofReal).1 hs), hpos] with x hx hxpos
    exact hx (ENNReal.ofReal_ne_zero_iff.mpr hxpos)
  have he : llr P Q =ᵐ[P] fun x => llr P R x - Real.log (u x) := by
    filter_upwards [hPR.ae_le (Measure.rnDeriv_mul_rnDeriv (κ := R) hPQ),
      Measure.rnDeriv_pos hPQ, hPQ.ae_le (Measure.rnDeriv_ne_top P Q),
      hPR.ae_le (Measure.rnDeriv_withDensity R hu.ennreal_ofReal), hpos] with x hx h1 h2 h3 h4
    change P.rnDeriv Q x * Q.rnDeriv R x = P.rnDeriv R x at hx
    unfold llr
    rw [← hx, h3, ENNReal.toReal_mul, ENNReal.toReal_ofReal h4.le,
      Real.log_mul (ENNReal.toReal_pos h1.ne' h2).ne' h4.ne', add_sub_cancel_right]
  have hi : Integrable (fun x => Real.log (u x)) P :=
    (integrable_map_measure hu.log.aestronglyMeasurable measurable_swap.aemeasurable).2 hadm.2.2.2.2.1
  have hiQ := (hint.sub hi).congr he.symm
  have hlog : (∫ x, Real.log (u x) ∂P) = (latentInfo M).toReal := by
    have ha := congrArg EReal.toReal hattain
    simp only [EReal.toReal_coe, EReal.toReal_neg, EReal.toReal_coe_ennreal] at ha
    unfold objective at ha
    rw [hEnt0] at ha
    rw [show P = M.jointLaw.map Prod.swap from rfl, integral_map measurable_swap.aemeasurable hu.log.aestronglyMeasurable]
    simpa [u, v] using neg_inj.mp (by simpa using ha)
  have hpq : P = Q := by
    apply InformationTheory.klDiv_eq_zero_iff.mp
    apply ((ENNReal.toReal_eq_toReal_iff' (InformationTheory.klDiv_ne_top_iff.mpr ⟨hPQ, hiQ⟩) ENNReal.zero_ne_top)).mp
    apply le_antisymm _ (by simp)
    rw [InformationTheory.toReal_klDiv hPQ hiQ, integral_congr_ae he, integral_sub hint hi, hlog,
      ← InformationTheory.toReal_klDiv_of_measure_eq hPR (by simp)]
    change (latentInfo M).toReal - _ + _ - _ ≤ _
    simpa [Measure.real] using (show (Q Set.univ).toReal ≤ 1 from
      (ENNReal.toReal_mono ENNReal.one_ne_top hmass).trans_eq (by simp))
  let F := fun (c : (Fin d → ℝ) × A) (e : Fin d → ℝ) i => M.mech i c.1 c.2 (e i)
  let D := fun (x : (Fin d → ℝ) × ((Fin d → ℝ) × A)) => ∏ i, dens i x.2.1 x.2.2 (x.1 i)
  have hD : Continuous D := by
    apply continuous_finsetProd
    intro i _
    exact (hreg i).2.2.comp (continuous_snd.prodMk ((continuous_apply i).comp continuous_fst))
  have hcond (c : (Fin d → ℝ) × A) : (Measure.pi M.noise).map (F c) =
      volume.withDensity (fun s => ENNReal.ofReal (D (s,c))) := by
    let f := fun i e => M.mech i c.1 c.2 e
    let t := fun i => dens i c.1 c.2
    have hf i : Measurable (f i) := (hM.2.2.1 i).comp (measurable_const.prodMk measurable_id)
    haveI (i : Fin d) : IsProbabilityMeasure ((M.noise i).map (f i)) :=
      Measure.isProbabilityMeasure_map (hf i).aemeasurable
    have hden i : (M.noise i).map (f i) = volume.withDensity (fun x => ENNReal.ofReal (t i x)) :=
      hdens i _ _
    have ht i : Integrable (t i) := by
      apply (lintegral_ofReal_ne_top_iff_integrable ((hreg i).2.1 c.1 c.2).continuous.aestronglyMeasurable
        (ae_of_all _ fun x => ((hreg i).1 c.1 c.2 x).le)).mp
      have hn := measure_ne_top ((M.noise i).map (f i)) Set.univ
      rwa [hden, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hn
    change (Measure.pi M.noise).map (fun x i => f i (x i)) = _
    rw [Measure.pi_map_pi (fun i => (hf i).aemeasurable)]
    apply Measure.pi_eq
    intro B hB
    rw [withDensity_apply _ (MeasurableSet.univ_pi hB)]
    change (∫⁻ x, ENNReal.ofReal (∏ i, t i (x i)) ∂(Measure.pi fun _ : Fin d => (volume : Measure ℝ)).restrict _) = _
    rw [Measure.restrict_pi_pi]
    rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod_dep fun i => (ht i).restrict)
      (ae_of_all _ fun x => Finset.prod_nonneg fun i _ => ((hreg i).1 c.1 c.2 (x i)).le),
      integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg]
    · apply Finset.prod_congr rfl
      intro i _
      rw [hden, withDensity_apply _ (hB i), ofReal_integral_eq_lintegral_ofReal (ht i).restrict
        (ae_of_all _ fun x => ((hreg i).1 c.1 c.2 x).le)]
    · exact fun i _ => integral_nonneg fun x => ((hreg i).1 c.1 c.2 x).le
  have hC : C = M.prev := by
    unfold C LatentSCM.jointLaw
    rw [Measure.map_map measurable_fst hm]
    change (M.prev.prod (Measure.pi M.noise)).map Prod.fst = M.prev
    simp
  have hPD : P = (volume.prod M.prev).withDensity (fun x => ENNReal.ofReal (D x)) := by
    ext B hB
    unfold P LatentSCM.jointLaw
    rw [Measure.map_map measurable_swap hm, Measure.map_apply (measurable_swap.comp hm) hB,
      Measure.prod_apply ((measurable_swap.comp hm) hB), withDensity_apply _ hB,
      ← lintegral_indicator hB, lintegral_prod_symm' _ (hD.measurable.ennreal_ofReal.indicator hB)]
    apply lintegral_congr
    intro c
    have hslice : MeasurableSet {s : Fin d → ℝ | (s,c) ∈ B} :=
      (measurable_id.prodMk measurable_const) hB
    have hf : Measurable (F c) := (measurable_snd.comp hm).comp (measurable_const.prodMk measurable_id)
    change Measure.pi M.noise ((F c) ⁻¹' {s | (s,c) ∈ B}) = _
    rw [← Measure.map_apply hf hslice, hcond, withDensity_apply _ hslice, ← lintegral_indicator hslice]
    rfl
  have hfst : P.map Prod.fst = μ := by
    unfold P μ
    rw [Measure.map_map measurable_fst measurable_swap]
    rfl
  have hμac : μ ≪ volume := by
    have hPac : P ≪ volume.prod M.prev := hPD ▸ withDensity_absolutelyContinuous _ _
    have hh := hPac.map measurable_fst
    simpa [hfst] using hh
  let m := μ.rnDeriv volume
  have hm' : Measurable (fun x : (Fin d → ℝ) × ((Fin d → ℝ) × A) => m x.1) :=
    (Measure.measurable_rnDeriv _ _).comp measurable_fst
  have hR : R = (volume.prod M.prev).withDensity (fun x => m x.1) := by
    change μ.prod C = _
    rw [hC]
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq μ volume hμac]
    exact prod_withDensity_left (Measure.measurable_rnDeriv _ _)
  have hae : (fun x => ENNReal.ofReal (D x)) =ᵐ[volume.prod M.prev]
      fun x => m x.1 * ENNReal.ofReal (u x) := by
    apply (withDensity_eq_iff_of_sigmaFinite hD.measurable.ennreal_ofReal.aemeasurable
      (hm'.mul hu.ennreal_ofReal).aemeasurable).mp
    rw [← hPD, hpq]
    unfold Q
    rw [hR, ← withDensity_mul _ hm' hu.ennreal_ofReal]
  obtain ⟨pj, hpFac, hpPos, hpReg, hpCont⟩ := hmodel φ
  have hcub (s) : v s ∈ unitCube d := fun i _ => hadm.2.1 _ i
  have hucont : Continuous u := by
    change Continuous (fun x : (Fin d → ℝ) × ((Fin d → ℝ) × A) =>
      model φ (v x.2.1, x.2.2) (v x.1))
    simp_rw [hpFac]
    apply continuous_finsetProd
    intro i _
    apply (hpCont i).comp_continuous (f := fun x : (Fin d → ℝ) × ((Fin d → ℝ) × A) => ((v x.2.1,x.2.2),v x.1 i))
    · exact ((hr.continuous.comp (continuous_fst.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_snd)).prodMk ((continuous_apply i).comp (hr.continuous.comp continuous_fst))
    · exact fun x => ⟨hcub _, hadm.2.1 _ i⟩
  have hDpos (x) : 0 < D x := Finset.prod_pos fun i _ => (hreg i).1 _ _ _
  have hupos (x) : 0 < u x := by
    dsimp [u]
    rw [hpFac]
    exact Finset.prod_pos fun i _ => hpPos i _ _ (hcub _) (hadm.2.1 _ i)
  have hall : ∀ᵐ s ∂(volume : Measure (Fin d → ℝ)), ∀ c, D (s,c) = (m s).toReal * u (s,c) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hae] with s hs
    have h := Measure.eq_of_ae_eq (μ := M.prev) (f := fun c => D (s,c))
      (g := fun c => (m s).toReal * u (s,c)) (by
        filter_upwards [hs] with c hc
        simpa only [Pi.mul_apply, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hDpos _).le,
          ENNReal.toReal_ofReal (hupos _).le] using congrArg ENNReal.toReal hc)
      (hD.comp (continuous_const.prodMk continuous_id))
      (continuous_const.mul (hucont.comp (continuous_const.prodMk continuous_id)))
    exact congrFun h
  have hratio (s : Fin d → ℝ) (c e : (Fin d → ℝ) × A) :
      D (s,c) * u (s,e) = D (s,e) * u (s,c) := by
    apply congrFun (Measure.eq_of_ae_eq (μ := volume) (f := fun s => D (s,c) * u (s,e))
      (g := fun s => D (s,e) * u (s,c)) _ _ _) s
    · filter_upwards [hall] with s hs
      rw [hs c, hs e]
      ring
    · exact (hD.comp (continuous_id.prodMk continuous_const)).mul (hucont.comp (continuous_id.prodMk continuous_const))
    · exact (hD.comp (continuous_id.prodMk continuous_const)).mul (hucont.comp (continuous_id.prodMk continuous_const))
  let V := Fin d → ℝ
  have dp (F : V → ℝ) (f : ℝ → ℝ) (y : V) (j : Fin d)
      (hF : DifferentiableAt ℝ F y) (hf : DifferentiableAt ℝ f (F y)) :
      pd (fun z => f (F z)) j y = deriv f (F y) * pd F j y := by
    change fderiv ℝ (f ∘ F) y _ = _
    rw [(hf.hasDerivAt.comp_hasFDerivAt y hF.hasFDerivAt).fderiv]
    rfl
  have ds (F : Fin d → V → ℝ) (y : V) (j : Fin d) (hF : ∀ i, DifferentiableAt ℝ (F i) y) :
      pd (fun z => ∑ i, F i z) j y = ∑ i, pd (F i) j y := by
    dsimp only [pd]
    rw [(HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hF i).hasFDerivAt)).fderiv]
    simp
  have jets (w : V → V) (f : Fin d → ℝ → ℝ) (hw : ∀ i, ContDiff ℝ 2 (fun z => w z i))
      (hf : ∀ i z, ContDiffAt ℝ 2 (f i) (w z i)) (j : Fin d) :
      (∀ y, pd (fun z => ∑ i, f i (w z i)) j y =
        ∑ i, deriv (f i) (w y i) * pd (fun z => w z i) j y) ∧
      ∀ y k, pd (pd (fun z => ∑ i, f i (w z i)) j) k y = ∑ i,
        (pd (pd (fun z => w z i) j) k y * deriv (f i) (w y i) +
         (pd (fun z => w z i) j y * pd (fun z => w z i) k y) * deriv (deriv (f i)) (w y i)) := by
    have hw' i := (hw i).differentiable (by decide)
    have hf' i z := (hf i z).differentiableAt (by decide)
    have h1 y : pd (fun z => ∑ i, f i (w z i)) j y = _ := (ds _ y j
      (fun i => (hf' i y).comp y (hw' i y))).trans
        (Finset.sum_congr rfl fun i _ => dp _ _ y j (hw' i y) (hf' i y))
    refine ⟨h1, fun y k => ?_⟩
    have hd i := ((hf i y).derivWithin (m := 1) (by decide)).differentiableAt (by decide)
    have hG i : DifferentiableAt ℝ (fun z => deriv (f i) (w z i)) y := by
      change DifferentiableAt ℝ ((deriv (f i)) ∘ fun z => w z i) y
      exact (hd i).comp y (hw' i y)
    have hB i : Differentiable ℝ (pd (fun z => w z i) j) :=
      ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ) : V)).contDiff.comp
        ((hw i).fderiv_right (m := 1) (by decide))).differentiable (by decide)
    rw [show pd (fun z => ∑ i, f i (w z i)) j = _ from funext h1,
      ds (fun i z => deriv (f i) (w z i) * pd (fun x => w x i) j z) y k (fun i => (hG i).mul (hB i y))]
    apply Finset.sum_congr rfl
    intro i _
    let G := fun z => deriv (f i) (w z i)
    let B := pd (fun z => w z i) j
    have hmul : pd (fun z => G z * B z) k y = G y * pd B k y + B y * pd G k y := by
      change fderiv ℝ (G * B) y _ = _
      rw [((hG i).hasFDerivAt.mul (hB i y).hasFDerivAt).fderiv]
      rfl
    rw [hmul]
    dsimp only [B, G]
    rw [dp _ _ y k (hw' i y) (hd i)]
    ring
  intro y i j k hjk
  obtain ⟨acts, hind⟩ := hvar y 0
  let q := fun a b t => Real.log (dens b 0 a t)
  let p := fun a b t => Real.log (pj b (v 0,a) t)
  let qd := fun a b t => q a b t - q (acts 0) b t
  let pf := fun a b t => p a b t - p (acts 0) b t
  have hq a b : ContDiff ℝ 2 (q a b) := ((hreg b).2.1 0 a).log (fun t => ((hreg b).1 _ _ t).ne')
  have hp' a b z : ContDiffAt ℝ 2 (p a b) (v z b) :=
    ((hpReg b (v 0,a) (hcub 0)).contDiffAt (isOpen_Ioo.mem_nhds (hadm.2.1 _ b))).log
      (hpPos b _ _ (hcub 0) (hadm.2.1 _ b)).ne'
  have hid a (z : V) : ∑ b, qd a b (z b) = ∑ b, pf a b (v z b) := by
    have H := congrArg Real.log (hratio z (0,a) (0,acts 0))
    rw [Real.log_mul (hDpos _).ne' (hupos _).ne', Real.log_mul (hDpos _).ne' (hupos _).ne'] at H
    have dl (a : A) : Real.log (D (z,(0,a))) = ∑ b, q a b (z b) :=
      Real.log_prod fun b _ => ((hreg b).1 _ _ _).ne'
    have ul (a : A) : Real.log (u (z,(0,a))) = ∑ b, p a b (v z b) := by
      dsimp [u]
      rw [hpFac]
      exact Real.log_prod fun b _ => (hpPos b _ _ (hcub 0) (hadm.2.1 _ b)).ne'
    rw [dl, ul, dl, ul] at H
    simp only [qd, pf, Finset.sum_sub_distrib]
    linarith
  have hW b : ContDiff ℝ 2 (fun z => v z b) :=
    (ContinuousLinearMap.proj (R := ℝ) b : V →L[ℝ] ℝ).contDiff.comp (hr.of_le (by decide))
  have hJ a := jets v (pf a) hW (fun b z => (hp' a b z).sub (hp' (acts 0) b z))
  have hI a := jets id (qd a) (fun b => (ContinuousLinearMap.proj (R := ℝ) b : V →L[ℝ] ℝ).contDiff)
    (fun b z => ((hq a b).sub (hq (acts 0) b)).contDiffAt)
  have hproj (b l : Fin d) : pd (fun z : V => z b) l = fun _ => (Pi.single l (1:ℝ) : V) b := by
    funext z
    change fderiv ℝ (fun x : V => x b) z _ = _
    rw [(hasFDerivAt_apply b z).fderiv]
    rfl
  have hprojApp (b l : Fin d) (z : V) : pd (fun x : V => x b) l z = (Pi.single l (1:ℝ) : V) b := congrFun (hproj b l) z
  have hz (a : A) (l : Fin d) := congrArg (fun F : V → ℝ => pd F l y) (funext (hid a))
  have hz2 (a : A) (l m : Fin d) := congrArg (fun F : V → ℝ => pd (pd F l) m y) (funext (hid a))
  let S := Fin d ⊕ Fin d
  let W := fun (l b : Fin d) => pd (fun z => v z b) l y
  let H := fun (l m b : Fin d) => pd (pd (fun z => v z b) l) m y
  let L1 := fun l => ∑ b : Fin d, W l b • (LinearMap.proj (R := ℝ) (φ := fun _ : S => ℝ) (Sum.inl b))
  let L2 := fun l m => ∑ b : Fin d, (H l m b • (LinearMap.proj (R := ℝ) (φ := fun _ : S => ℝ) (Sum.inl b)) +
    (W l b * W m b) • LinearMap.proj (Sum.inr b))
  let vec := fun a => Sum.elim (fun b => deriv (pf a b) (v y b)) (fun b => deriv (deriv (pf a b)) (v y b))
  have eq1 a l : deriv (qd a l) (y l) = L1 l (vec a) := by
    have hh := ((hI a l).1 y).symm.trans ((hz a l).trans ((hJ a l).1 y))
    have hleft : (∑ b, deriv (qd a b) (y b) * pd (fun z : V => z b) l y) = deriv (qd a l) (y l) := by
      rw [Finset.sum_eq_single l]
      · rw [hprojApp l l y, Pi.single_eq_same, mul_one]
      · intro b _ hbl
        rw [hprojApp b l y, Pi.single_eq_of_ne hbl, mul_zero]
      · simp
    apply hleft.symm.trans
    apply hh.trans
    simp [L1, W, vec, LinearMap.sum_apply, mul_comm]
  have eq2 a l m : (if l = m then deriv (deriv (qd a l)) (y l) else 0) = L2 l m (vec a) := by
    have hh := ((hI a l).2 y m).symm.trans ((hz2 a l m).trans ((hJ a l).2 y m))
    have hc (t : ℝ) : pd (fun _ : V => t) m y = 0 := by
      change fderiv ℝ (fun _ : V => t) y _ = 0
      rw [fderiv_const_apply]
      rfl
    have hleft : (∑ b, (pd (pd (fun z : V => z b) l) m y * deriv (qd a b) (y b) +
        (pd (fun z : V => z b) l y * pd (fun z : V => z b) m y) * deriv (deriv (qd a b)) (y b))) =
        (if l = m then deriv (deriv (qd a l)) (y l) else 0) := by
      rw [Finset.sum_eq_single l]
      · rw [hproj l l, hc, zero_mul, zero_add, Pi.single_eq_same]
        by_cases he : l = m
        · subst m
          simp [hprojApp, Pi.single_eq_same]
        · rw [hprojApp, Pi.single_eq_of_ne he]
          simp [he]
      · intro b _ hbl
        rw [hproj b l, hc, zero_mul, zero_add, Pi.single_eq_of_ne hbl, zero_mul, zero_mul]
      · simp
    apply hleft.symm.trans
    apply hh.trans
    simp [L2, H, W, vec, LinearMap.sum_apply]
  have hd1 a b t : deriv (qd a b) t = deriv (q a b) t - deriv (q (acts 0) b) t :=
    (((hq a b).differentiable (by decide) t).hasDerivAt.sub
      ((hq (acts 0) b).differentiable (by decide) t).hasDerivAt).deriv
  have hdq a b : Differentiable ℝ (deriv (q a b)) := by
    simpa only [iteratedDeriv_one] using (hq a b).differentiable_iteratedDeriv 1 (by decide)
  have hd2 a b t : deriv (deriv (qd a b)) t = deriv (deriv (q a b)) t - deriv (deriv (q (acts 0) b)) t := by
    rw [show deriv (qd a b) = _ from funext (hd1 a b)]
    exact ((hdq a b t).hasDerivAt.sub (hdq (acts 0) b t).hasDerivAt).deriv
  let T : (S → ℝ) →ₗ[ℝ] (S → ℝ) := LinearMap.pi (Sum.elim L1 fun l => L2 l l)
  have hTv (a : A) : T (vec a) = scoreVec dens y 0 a - scoreVec dens y 0 (acts 0) := by
    ext b
    cases b with
    | inl l => exact (eq1 a l).symm.trans (hd1 a l _)
    | inr l => exact (by simpa using (eq2 a l l).symm : L2 l l (vec a) = _).trans (hd2 a l _)
  have hli : LinearIndependent ℝ (fun l : Fin (2*d) => vec (acts l.succ)) := by
    apply LinearIndependent.of_comp T
    simpa only [Function.comp_def, hTv] using hind
  have htop := hli.span_eq_top_of_card_eq_finrank' (by simp [S]; omega)
  have hker : Submodule.span ℝ (Set.range fun l : Fin (2*d) => vec (acts l.succ)) ≤
      LinearMap.ker (L2 j k) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l,rfl⟩
    simpa [hjk] using (eq2 (acts l.succ) j k).symm
  rw [htop] at hker
  have hh : L2 j k (Pi.single (Sum.inr i) 1) = 0 := hker (by trivial)
  have test (b : Fin d) : ((Sum.inr b : S) = Sum.inr i) ↔ b = i := ⟨Sum.inr.inj, congrArg Sum.inr⟩
  simpa [L2, W, LinearMap.sum_apply, Pi.single_apply, test] using hh

end IActThereforeIAm
