-- Prove2me | solution 1 for KLP2012.Bridges.splitCappedCash
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T17:51:38.153332+00:00
-- url     : https://prove2.me/submissions/b13830da-cca1-4b61-a8d2-f40127ee9f5d

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (q δ : ℝ) (hq : 0<q) (hδ : 0≤δ) (s : ℝ≥0) (T : Ω → ℝ≥0∞) (hT : Measurable T) :
    let C (ω : Ω) := ∫ t in {t : ℝ|0≤t ∧ t≤(s:ℝ) ∧ ENNReal.ofReal t<T ω},Real.exp (-q*t)*δ
    let E (ω : Ω) := ∫ t in {t : ℝ|(s:ℝ)<t ∧ ENNReal.ofReal t<T ω},Real.exp (-q*t)*δ
    Integrable C P ∧ Integrable E P ∧ (∫ ω,C ω ∂P)≤δ*(s:ℝ) ∧
    (∀ ω,(∫ t in {t : ℝ|0≤t ∧ ENNReal.ofReal t<T ω},Real.exp (-q*t)*δ)=C ω+E ω) ∧
    (∀ ω,(∫ t in {t : ℝ|0≤t ∧ ENNReal.ofReal t<T ω},
        Real.exp (-q*t)*(if s<t.toNNReal then δ else 0))=E ω) := by
  intro C E
  classical
  let g (t : ℝ) := Real.exp (-q*t)*δ
  let A (ω : Ω) := {t : ℝ|0≤t ∧ ENNReal.ofReal t<T ω}
  let B (ω : Ω) := {t : ℝ|0≤t ∧ t≤(s:ℝ) ∧ ENNReal.ofReal t<T ω}
  let D (ω : Ω) := {t : ℝ|(s:ℝ)<t ∧ ENNReal.ofReal t<T ω}
  have hAm (ω : Ω) : MeasurableSet (A ω) :=
    measurableSet_Ici.inter (measurableSet_lt ENNReal.measurable_ofReal measurable_const)
  have hBm (ω : Ω) : MeasurableSet (B ω) :=
    measurableSet_Ici.inter (measurableSet_Iic.inter (measurableSet_lt ENNReal.measurable_ofReal measurable_const))
  have hDm (ω : Ω) : MeasurableSet (D ω) :=
    measurableSet_Ioi.inter (measurableSet_lt ENNReal.measurable_ofReal measurable_const)
  have hG : IntegrableOn g (Ici 0) := by
    rw [IntegrableOn,←restrict_Ioi_eq_restrict_Ici]
    exact (integrableOn_exp_mul_Ioi (neg_neg_of_pos hq) 0).mul_const δ
  have hg0 (t : ℝ) : 0≤g t := mul_nonneg (Real.exp_nonneg _) hδ
  have hDm' (ω : Ω) : D ω ⊆ Ici 0 := fun t ht=>s.2.trans ht.1.le
  have hBound (S : Set ℝ) (hS : MeasurableSet S) (hh : S ⊆ Ici 0) :
      0≤(∫ t in S,g t) ∧ (∫ t in S,g t)≤δ/q := by
    have H : (∫ t in Ici (0:ℝ),g t)=δ/q := by
      unfold g
      rw [←restrict_Ioi_eq_restrict_Ici,integral_mul_const,integral_exp_mul_Ioi (neg_neg_of_pos hq)]
      simp only [mul_zero,Real.exp_zero]
      ring
    exact ⟨integral_nonneg hg0,(setIntegral_mono_set hG (ae_of_all _ hg0)
      (Eventually.of_forall hh)).trans_eq H⟩
  have hh (S : Ω → Set ℝ) (hMs : MeasurableSet {p : Ω×ℝ|p.2∈S p.1})
      (hS : ∀ ω,MeasurableSet (S ω)) (hSub : ∀ ω,S ω ⊆ Ici 0) :
      Integrable (fun ω=>∫ t in S ω,g t) P := by
    have hm : Measurable (fun p : Ω×ℝ=>({p : Ω×ℝ|p.2∈S p.1}).indicator (fun v=>g v.2) p) :=
      ((show Continuous g by dsimp [g]; fun_prop).measurable.comp measurable_snd).indicator hMs
    have hp := hm.stronglyMeasurable.integral_prod_right' (ν:=volume) |>.measurable
    apply (integrable_const (δ/q)).mono' _ (ae_of_all _ (fun ω=>by
      obtain ⟨hl,hr⟩ := hBound (S ω) (hS ω) (hSub ω)
      rwa [Real.norm_eq_abs,abs_of_nonneg hl]))
    apply hp.aestronglyMeasurable.congr
    exact ae_of_all _ (fun ω=>by
      change (∫ t,( {p : Ω×ℝ | p.2 ∈ S p.1}).indicator (fun v=>g v.2) (ω,t))=(∫ t in S ω,g t)
      rw [←integral_indicator (hS ω)]
      rfl)
  have hclock : MeasurableSet {p : Ω×ℝ|ENNReal.ofReal p.2<T p.1} :=
    measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (hT.comp measurable_fst)
  have hCI : Integrable C P := hh B
    ((measurableSet_le measurable_const measurable_snd).inter
      ((measurableSet_le measurable_snd measurable_const).inter hclock)) hBm
      (fun _ _ h=>h.1)
  have hEI : Integrable E P := hh D ((measurableSet_lt measurable_const measurable_snd).inter hclock)
    hDm hDm'
  have hCL (ω : Ω) : C ω≤δ*(s:ℝ) := by
    have hBsub : B ω ⊆ Icc 0 (s:ℝ) := fun _ h=>⟨h.1,h.2.1⟩
    have hBI : IntegrableOn g (B ω) := hG.mono_set (fun _ h=>h.1)
    have hDI : IntegrableOn (fun _ : ℝ=>δ) (B ω) :=
      (integrableOn_const (measure_Icc_lt_top.ne)).mono_set hBsub
    have hL (t : ℝ) (ht : t∈B ω) : g t≤δ := by
      exact mul_le_of_le_one_left hδ (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq.le) ht.1))
    have hc := setIntegral_mono_on hBI hDI (hBm ω) hL
    have hD : (∫ _ in B ω,δ) ≤ ∫ _ in Icc 0 (s:ℝ),δ :=
      setIntegral_mono_set (integrableOn_const measure_Icc_lt_top.ne) (ae_of_all _ (fun _=>hδ))
        (Eventually.of_forall hBsub)
    have hI : (∫ _ in Icc 0 (s:ℝ),δ) = δ*(s:ℝ) := by
      rw [setIntegral_const,smul_eq_mul,Measure.real,Real.volume_Icc,sub_zero,
        ENNReal.toReal_ofReal (show (0:ℝ) ≤ (s:ℝ) from s.2),mul_comm]
    exact (hc.trans hD).trans_eq hI
  refine ⟨hCI,hEI,(integral_mono hCI (integrable_const _) hCL).trans_eq (by simp),?_,?_⟩
  · intro ω
    have hUnion : A ω=B ω∪D ω := by
      ext t
      constructor
      · intro ht
        by_cases h : t≤(s:ℝ)
        · exact Or.inl ⟨ht.1,h,ht.2⟩
        · exact Or.inr ⟨lt_of_not_ge h,ht.2⟩
      · rintro (h|h)
        · exact ⟨h.1,h.2.2⟩
        · exact ⟨s.2.trans h.1.le,h.2⟩
    have hDis : Disjoint (B ω) (D ω) := Set.disjoint_left.mpr (fun _ h₁ h₂=>h₂.1.not_ge h₁.2.1)
    change (∫ t in A ω,g t)=(∫ t in B ω,g t)+∫ t in D ω,g t
    rw [hUnion,setIntegral_union hDis (hDm ω) (hG.mono_set (fun _ h=>h.1)) (hG.mono_set (hDm' ω))]
  · intro ω
    have hEq (t : ℝ) (ht : t∈A ω) : Real.exp (-q*t)*(if s<t.toNNReal then δ else 0) =
        (Ioi (s:ℝ)).indicator g t := by
      have he : s<t.toNNReal ↔ (s:ℝ)<t := by rw [←NNReal.coe_lt_coe,Real.coe_toNNReal t ht.1]
      by_cases hh : (s:ℝ)<t <;> simp [he,hh,indicator_apply,g,mem_Ioi]
    change (∫ t in A ω,_) = ∫ t in D ω,g t
    rw [setIntegral_congr_fun (hAm ω) hEq,integral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi]
    have hSet : Ioi (s:ℝ) ∩ A ω = D ω := by
      ext t
      exact ⟨fun h=>⟨h.1,h.2.2⟩,fun h=>⟨h.1,s.2.trans h.1.le,h.2⟩⟩
    rw [hSet]
