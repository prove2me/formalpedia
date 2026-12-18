-- Prove2me | solution 1 for SelDisclosure.proposition_11
-- status  : ACCEPTED   (disprove)
-- author  : @amenyxia
-- created : 2026-12-18T08:39:37.919433+00:00
-- url     : https://prove2.me/submissions/b0a189dc-1e7c-4aa3-af23-0224db84eb9e

import Mathlib
import Definitions.hex_d2.hex_9a.Def_SelDisclosure_MainTextData
import Definitions.hex_c5.hex_97.Def_SelDisclosure_IsImitationEq
import Definitions.hex_42.hex_49.Def_SelDisclosure_Splinters

open MeasureTheory ProbabilityTheory Filter
open SelDisclosure
open Classical

section Counterexample11

private noncomputable def gfun (x : ℝ) : ℝ := max 0 (6 * x * (1 - x))

private lemma gfun_nonneg (x : ℝ) : 0 ≤ gfun x := le_max_left _ _

private lemma gfun_support (x : ℝ) (hx : x ∉ Set.Icc (0 : ℝ) 1) : gfun x = 0 := by
  unfold gfun
  apply max_eq_left
  simp only [Set.mem_Icc, not_and_or, not_le] at hx
  rcases hx with h | h <;> nlinarith

private lemma gfun_of_mem (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : gfun x = 6 * x * (1 - x) := by
  unfold gfun
  apply max_eq_right
  nlinarith [hx.1, hx.2]

private lemma gfun_eq_indicator : gfun = Set.indicator (Set.Icc 0 1) (fun x => 6 * x * (1 - x)) := by
  funext x
  by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
  · rw [Set.indicator_of_mem hx, gfun_of_mem x hx]
  · rw [Set.indicator_of_notMem hx, gfun_support x hx]

private lemma gfun_cont : Continuous gfun := continuous_const.max (by fun_prop)

private lemma gfun_integrable : Integrable gfun := by
  rw [gfun_eq_indicator]
  exact (Continuous.integrableOn_Icc (by fun_prop)).integrable_indicator measurableSet_Icc

private lemma gfun_total : ∫ x, gfun x = 1 := by
  rw [gfun_eq_indicator, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hfn : (fun x : ℝ => 6 * x * (1 - x)) = fun x => 6 * x - 6 * x ^ 2 := by funext x; ring
  rw [hfn, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  · simp [integral_pow]; norm_num
  · exact (by fun_prop : Continuous fun x : ℝ => 6 * x).intervalIntegrable _ _
  · exact (by fun_prop : Continuous fun x : ℝ => 6 * x ^ 2).intervalIntegrable _ _

private noncomputable def pfun (x : ℝ) : ℝ := 6 * x * (1 - x)

private lemma pfun_contDiff : ContDiff ℝ ⊤ pfun := by unfold pfun; fun_prop

private lemma leftDerivIter_gfun (n : ℕ) :
    ∀ y ∈ Set.Ioc (0 : ℝ) 1, leftDerivIter gfun n y = iteratedDeriv n pfun y := by
  induction n with
  | zero =>
    intro y hy
    simp only [leftDerivIter, iteratedDeriv_zero]
    exact gfun_of_mem y (Set.Ioc_subset_Icc_self hy)
  | succ n ih =>
    intro y hy
    simp only [leftDerivIter]
    have hev : leftDerivIter gfun n =ᶠ[nhdsWithin y (Set.Iic y)] iteratedDeriv n pfun := by
      have : Set.Ioc 0 y ∈ nhdsWithin y (Set.Iic y) := Ioc_mem_nhdsLE hy.1
      filter_upwards [this] with z hz
      exact ih z ⟨hz.1, hz.2.trans hy.2⟩
    rw [hev.derivWithin_eq (ih y hy)]
    have hd : DifferentiableAt ℝ (iteratedDeriv n pfun) y :=
      (pfun_contDiff.differentiable_iteratedDeriv n (by simp)) y
    rw [hd.derivWithin (uniqueDiffWithinAt_Iic y), iteratedDeriv_succ]

private lemma gfun_mainText : ∀ n : ℕ, ∀ x ∈ Set.Ioc (0 : ℝ) 1,
    DifferentiableWithinAt ℝ (leftDerivIter gfun n) (Set.Iic x) x := by
  intro n x hx
  have hev : leftDerivIter gfun n =ᶠ[nhdsWithin x (Set.Iic x)] iteratedDeriv n pfun := by
    have : Set.Ioc 0 x ∈ nhdsWithin x (Set.Iic x) := Ioc_mem_nhdsLE hx.1
    filter_upwards [this] with z hz
    exact leftDerivIter_gfun n z ⟨hz.1, hz.2.trans hx.2⟩
  have hd : DifferentiableAt ℝ (iteratedDeriv n pfun) x :=
    (pfun_contDiff.differentiable_iteratedDeriv n (by simp)) x
  exact hd.differentiableWithinAt.congr_of_eventuallyEq hev (leftDerivIter_gfun n x hx)

private noncomputable def G0 : Game 2 (Fin 2) where
  θ := ![0, 1]
  θ_mono := by intro a b h; fin_cases a <;> fin_cases b <;> simp_all
  prior := ![1, 0]
  prior_nonneg := by intro j; fin_cases j <;> simp
  prior_sum := by simp
  f := fun j d => if d = j then 1 else 0
  f_nonneg := by intro j d; split_ifs <;> norm_num
  f_sum := by intro j; simp
  g := fun _ => gfun
  g_nonneg := fun _ x => gfun_nonneg x
  g_support := fun _ x hx => gfun_support x hx
  g_integrable := fun _ => gfun_integrable
  g_total := fun _ => gfun_total

private lemma G0_mainText : MainTextData G0 :=
  ⟨gfun, fun _ => rfl, gfun_cont.continuousOn, by simp [gfun], gfun_mainText⟩

private lemma dataset_G0_apply (t : ℝ × Fin 2) (d : Fin 2) :
    dataset G0 t d = if d = t.2 then t.1 else 0 := by
  simp [dataset, G0]

private lemma measurable_dataset_generic {D : Type*} [Fintype D] (G : Game 2 D) :
    Measurable (dataset G) := by
  refine measurable_pi_lambda _ fun d => ?_
  have h1 : Measurable fun t : ℝ × Fin 2 => t.1 := measurable_fst
  have h2 : Measurable fun t : ℝ × Fin 2 => G.f t.2 d :=
    (measurable_of_countable (fun j : Fin 2 => G.f j d)).comp measurable_snd
  exact h1.mul h2

private noncomputable def e0 : Fin 2 → ℝ := ![1, 0]
private noncomputable def e1 : Fin 2 → ℝ := ![0, 1]

private lemma e0_belief : IsBeliefVec e0 := by
  refine ⟨fun j => by fin_cases j <;> norm_num [e0], by simp [e0]⟩

private lemma e1_belief : IsBeliefVec e1 := by
  refine ⟨fun j => by fin_cases j <;> norm_num [e1], by simp [e1]⟩

private lemma canSend_self_generic {D : Type*} [Fintype D] (G : Game 2 D)
    (t : ℝ × Fin 2) (ht : t.1 ∈ Set.Icc (0 : ℝ) 1) :
    CanSend (dataset G t) (dataset G t) :=
  ⟨fun d => mul_nonneg ht.1 (G.f_nonneg t.2 d), le_rfl⟩

private lemma outcomeAt_eq_of_generic {D : Type*} [Fintype D] (G : Game 2 D)
    (β : (D → ℝ) → Fin 2 → ℝ) (t : ℝ × Fin 2) (ht : t.1 ∈ Set.Icc (0 : ℝ) 1)
    (hopt : ∀ m', CanSend (dataset G t) m' → postMean G β m' ≤ postMean G β (dataset G t)) :
    outcomeAt G β (dataset G t) = postMean G β (dataset G t) := by
  apply le_antisymm
  · apply csSup_le
    · exact ⟨_, dataset G t, canSend_self_generic G t ht, rfl⟩
    · rintro _ ⟨m', hm', rfl⟩; exact hopt m' hm'
  · apply le_csSup
    · refine ⟨postMean G β (dataset G t), ?_⟩
      rintro _ ⟨m', hm', rfl⟩; exact hopt m' hm'
    · exact ⟨dataset G t, canSend_self_generic G t ht, rfl⟩

private lemma imitEq_e0_of_prior10 {D : Type*} [Fintype D] (G : Game 2 D)
    (hθ : G.θ = ![0, 1]) (hp : G.prior = ![1, 0]) (hg : G.g = fun _ => gfun) :
    IsImitationEq G (Kernel.deterministic (dataset G) (measurable_dataset_generic G)) (fun _ => e0) := by
  let σ := Kernel.deterministic (dataset G) (measurable_dataset_generic G)
  let β : (D → ℝ) → Fin 2 → ℝ := fun _ => e0
  have hmk : IsMarkovKernel σ := by unfold σ; infer_instance
  have hmeas_ds := measurable_dataset_generic G
  have hmeas_pair : Measurable (fun t : ℝ × Fin 2 => (t, dataset G t)) := measurable_id.prodMk hmeas_ds
  have htl : typeLaw G =
      (volume.withDensity (fun μ => ENNReal.ofReal (gfun μ))).map (fun μ : ℝ => (μ, (0 : Fin 2))) := by
    simp [typeLaw, hp, hg, Fin.sum_univ_two]
  have htl_fin : IsFiniteMeasure (typeLaw G) := by
    rw [htl]
    have : IsFiniteMeasure (volume.withDensity (fun μ => ENNReal.ofReal (gfun μ))) := by
      constructor
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
        ← ofReal_integral_eq_lintegral_ofReal gfun_integrable (ae_of_all _ gfun_nonneg),
        gfun_total, ENNReal.ofReal_one]
      exact ENNReal.one_lt_top
    infer_instance
  have hjl : jointLaw G σ = (typeLaw G).map (fun t => (t, dataset G t)) := by
    ext S hS
    rw [jointLaw, Measure.compProd_apply hS, Measure.map_apply hmeas_pair hS]
    have hcongr : (fun a => σ a (Prod.mk a ⁻¹' S)) =
        fun a => Set.indicator ((fun t => (t, dataset G t)) ⁻¹' S) (fun _ => 1) a := by
      ext a
      have hm : MeasurableSet (Prod.mk a ⁻¹' S) := hS.preimage (measurable_const.prodMk measurable_id)
      dsimp only [σ]
      rw [Kernel.deterministic_apply, Measure.dirac_apply' (dataset G a) hm, Set.indicator_apply]
      by_cases h : (a, dataset G a) ∈ S <;> simp [h]
    rw [hcongr, lintegral_indicator (hS.preimage hmeas_pair)]; simp
  have hml : msgLaw G σ = (typeLaw G).map (dataset G) := by
    rw [msgLaw, hjl, Measure.map_map measurable_snd hmeas_pair]; rfl
  have hpm_0 : ∀ m, postMean G β m = 0 := fun m => by
    simp [postMean, β, e0, hθ, Fin.sum_univ_two]
  refine ⟨⟨hmk, fun _ => e0_belief, ⟨fun _ => measurable_const, ?_⟩, ?_⟩, ?_⟩
  · intro j A hA
    have hset_meas : MeasurableSet {p : (ℝ × Fin 2) × (D → ℝ) | p.1.2 = j ∧ p.2 ∈ A} :=
      ((measurableSet_eq.preimage measurable_snd).preimage measurable_fst).inter (hA.preimage measurable_snd)
    have hofReal : Measurable fun m => ENNReal.ofReal (β m j) :=
      ENNReal.measurable_ofReal.comp measurable_const
    have hm0 : Measurable (fun μ : ℝ => (μ, (0 : Fin 2))) := measurable_id.prodMk measurable_const
    have hpre_meas : MeasurableSet ((fun t : ℝ × Fin 2 => (t, dataset G t)) ⁻¹'
        {p : (ℝ × Fin 2) × (D → ℝ) | p.1.2 = j ∧ p.2 ∈ A}) := hset_meas.preimage hmeas_pair
    have hcomp_meas : Measurable fun x => ENNReal.ofReal (β (dataset G x) j) :=
      hofReal.comp hmeas_ds
    rw [hjl, Measure.map_apply hmeas_pair hset_meas, hml, setLIntegral_map hA hofReal hmeas_ds,
      htl, Measure.map_apply hm0 hpre_meas,
      setLIntegral_map (hA.preimage hmeas_ds) hcomp_meas hm0]
    rcases j with ⟨_ | _ | n, hj⟩
    · have hj0 : (⟨0, hj⟩ : Fin 2) = 0 := rfl
      rw [hj0]
      have hpre_eq : (fun μ : ℝ => (μ, (0 : Fin 2))) ⁻¹'
          ((fun t : ℝ × Fin 2 => (t, dataset G t)) ⁻¹'
            {p : (ℝ × Fin 2) × (D → ℝ) | p.1.2 = 0 ∧ p.2 ∈ A}) =
          (fun μ : ℝ => dataset G (μ, 0)) ⁻¹' A := by ext μ; simp
      rw [hpre_eq]
      have hset : Set.EqOn (fun x => ENNReal.ofReal (β (dataset G (x, 0)) 0)) (fun _ => 1)
          ((fun μ : ℝ => (μ, (0 : Fin 2))) ⁻¹' (dataset G ⁻¹' A)) := by
        intro μ _; simp [β, e0]
      rw [setLIntegral_congr_fun ((hA.preimage hmeas_ds).preimage hm0) hset]; simp; rfl
    · have hj1 : (⟨1, hj⟩ : Fin 2) = 1 := rfl
      rw [hj1]
      have hpre_eq : (fun μ : ℝ => (μ, (0 : Fin 2))) ⁻¹'
          ((fun t : ℝ × Fin 2 => (t, dataset G t)) ⁻¹'
            {p : (ℝ × Fin 2) × (D → ℝ) | p.1.2 = 1 ∧ p.2 ∈ A}) = ∅ := by ext μ; simp
      rw [hpre_eq, measure_empty]
      have hset : Set.EqOn (fun x => ENNReal.ofReal (β (dataset G (x, 0)) 1)) (fun _ => 0)
          ((fun μ : ℝ => (μ, (0 : Fin 2))) ⁻¹' (dataset G ⁻¹' A)) := by
        intro μ _; simp [β, e0]
      rw [setLIntegral_congr_fun ((hA.preimage hmeas_ds).preimage hm0) hset]; simp
    · omega
  · intro t ht
    have hnotin : dataset G t ∉ {m | ¬ (CanSend (dataset G t) m ∧
        ∀ m', CanSend (dataset G t) m' → postMean G β m' ≤ postMean G β m)} := by
      simp only [Set.mem_ofPred_eq, not_not]
      exact ⟨canSend_self_generic G t ht, fun m' _ => by simp [hpm_0]⟩
    refine measure_mono_null (t := {dataset G t}ᶜ) (fun m hm hmeq => hnotin ?_) ?_
    · rw [Set.mem_singleton_iff] at hmeq; rwa [hmeq] at hm
    · rw [Kernel.deterministic_apply, Measure.dirac_apply' _ (measurableSet_singleton _).compl]; simp
  · intro t ht
    refine ⟨?_, ?_, fun _ => Kernel.deterministic_apply hmeas_ds t⟩
    · have hnotin : dataset G t ∉ (completeDatasets G)ᶜ := by
        simp only [Set.mem_compl_iff, not_not, completeDatasets, Set.mem_ofPred_eq]
        exact ⟨t.1, ht, t.2, rfl⟩
      refine measure_mono_null (t := {dataset G t}ᶜ) (fun m hm hmeq => hnotin ?_) ?_
      · rw [Set.mem_singleton_iff] at hmeq; rwa [hmeq] at hm
      · rw [Kernel.deterministic_apply, Measure.dirac_apply' _ (measurableSet_singleton _).compl]; simp
    · intro hlt
      exfalso
      rw [outcomeAt_eq_of_generic G β t ht (fun m' _ => by simp [hpm_0]), hpm_0] at hlt
      rcases t with ⟨μ, ⟨_ | _ | n, hj⟩⟩
      · have hj0 : (⟨0, hj⟩ : Fin 2) = 0 := rfl; rw [hj0] at hlt; simp [hθ] at hlt
      · have hj1 : (⟨1, hj⟩ : Fin 2) = 1 := rfl; rw [hj1] at hlt; simp [hθ] at hlt; norm_num at hlt
      · omega

private noncomputable def βP (m : Fin 2 → ℝ) : Fin 2 → ℝ :=
  if m 0 = 0 ∧ 0 < m 1 then e1 else e0

private lemma measurable_βP : ∀ j, Measurable fun m => βP m j := by
  intro j
  have hset : MeasurableSet {m : Fin 2 → ℝ | m 0 = 0 ∧ 0 < m 1} :=
    (measurableSet_eq.preimage (measurable_pi_apply 0)).inter
      (measurableSet_lt measurable_const (measurable_pi_apply 1))
  have : (fun m => βP m j) = fun m => if m 0 = 0 ∧ 0 < m 1 then e1 j else e0 j := by
    ext m; unfold βP; split_ifs <;> rfl
  rw [this]
  exact Measurable.ite hset measurable_const measurable_const

private lemma postMean_βP (m : Fin 2 → ℝ) :
    postMean G0 βP m = if m 0 = 0 ∧ 0 < m 1 then 1 else 0 := by
  simp only [postMean, G0, Fin.sum_univ_two]; unfold βP; split_ifs <;> simp [e0, e1]

private lemma imitEq_P :
    IsImitationEq G0 (Kernel.deterministic (dataset G0) (measurable_dataset_generic G0)) βP := by
  let σ0 := Kernel.deterministic (dataset G0) (measurable_dataset_generic G0)
  have hmk : IsMarkovKernel σ0 := by unfold σ0; infer_instance
  have hmeas_ds := measurable_dataset_generic G0
  have hmeas_pair : Measurable (fun t : ℝ × Fin 2 => (t, dataset G0 t)) := measurable_id.prodMk hmeas_ds
  have htl : typeLaw G0 =
      (volume.withDensity (fun μ => ENNReal.ofReal (gfun μ))).map (fun μ : ℝ => (μ, (0 : Fin 2))) := by
    simp [typeLaw, G0, Fin.sum_univ_two]
  have htl_fin : IsFiniteMeasure (typeLaw G0) := by
    rw [htl]
    have : IsFiniteMeasure (volume.withDensity (fun μ => ENNReal.ofReal (gfun μ))) := by
      constructor
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
        ← ofReal_integral_eq_lintegral_ofReal gfun_integrable (ae_of_all _ gfun_nonneg),
        gfun_total, ENNReal.ofReal_one]
      exact ENNReal.one_lt_top
    infer_instance
  have hjl : jointLaw G0 σ0 = (typeLaw G0).map (fun t => (t, dataset G0 t)) := by
    ext S hS
    rw [jointLaw, Measure.compProd_apply hS, Measure.map_apply hmeas_pair hS]
    have hcongr : (fun a => σ0 a (Prod.mk a ⁻¹' S)) =
        fun a => Set.indicator ((fun t => (t, dataset G0 t)) ⁻¹' S) (fun _ => 1) a := by
      ext a
      have hm : MeasurableSet (Prod.mk a ⁻¹' S) := hS.preimage (measurable_const.prodMk measurable_id)
      dsimp only [σ0]
      rw [Kernel.deterministic_apply, Measure.dirac_apply' (dataset G0 a) hm, Set.indicator_apply]
      by_cases h : (a, dataset G0 a) ∈ S <;> simp [h]
    rw [hcongr, lintegral_indicator (hS.preimage hmeas_pair)]; simp
  have hml : msgLaw G0 σ0 = (typeLaw G0).map (dataset G0) := by
    rw [msgLaw, hjl, Measure.map_map measurable_snd hmeas_pair]; rfl
  have hopt_P : ∀ t : ℝ × Fin 2, t.1 ∈ Set.Icc (0 : ℝ) 1 →
      ∀ m', CanSend (dataset G0 t) m' → postMean G0 βP m' ≤ postMean G0 βP (dataset G0 t) := by
    rintro ⟨μ, ⟨_ | _ | n, hj⟩⟩ ht m' hm'
    · have hj0 : (⟨0, hj⟩ : Fin 2) = 0 := rfl; rw [hj0] at hm' ⊢
      have h1 : m' 1 = 0 := by
        have a := hm'.1 1; have b := hm'.2 1; simp only [Pi.zero_apply] at a
        change m' 1 ≤ dataset G0 (μ, 0) 1 at b
        rw [dataset_G0_apply] at b; norm_num at b; linarith
      rw [postMean_βP m', if_neg (by simp [h1]), postMean_βP, if_neg]; simp [dataset_G0_apply]
    · have hj1 : (⟨1, hj⟩ : Fin 2) = 1 := rfl; rw [hj1] at hm' ⊢
      by_cases hμ : 0 < μ
      · have hpm : postMean G0 βP (dataset G0 (μ, 1)) = 1 := by
          rw [postMean_βP, if_pos]; simp [dataset_G0_apply, hμ]
        rw [hpm, postMean_βP]; split_ifs <;> norm_num
      · have hμ0 : μ = 0 := le_antisymm (not_lt.mp hμ) ht.1
        have hm'eq : m' = dataset G0 (μ, 1) := by
          funext d; have a := hm'.1 d; have b := hm'.2 d; simp only [Pi.zero_apply] at a
          change m' d ≤ dataset G0 (μ, 1) d at b
          rw [dataset_G0_apply] at b ⊢; simp only [hμ0] at b ⊢; split_ifs at b ⊢ <;> linarith
        rw [hm'eq]
    · omega
  refine ⟨⟨hmk, fun m => by unfold βP; split_ifs <;> [exact e1_belief; exact e0_belief],
      ⟨measurable_βP, ?_⟩, ?_⟩, ?_⟩
  · intro j A hA
    have hset_meas : MeasurableSet {p : (ℝ × Fin 2) × (Fin 2 → ℝ) | p.1.2 = j ∧ p.2 ∈ A} :=
      ((measurableSet_eq.preimage measurable_snd).preimage measurable_fst).inter (hA.preimage measurable_snd)
    have hofReal : Measurable fun m => ENNReal.ofReal (βP m j) :=
      ENNReal.measurable_ofReal.comp (measurable_βP j)
    have hm0 : Measurable (fun μ : ℝ => (μ, (0 : Fin 2))) := measurable_id.prodMk measurable_const
    have hpre_meas : MeasurableSet ((fun t : ℝ × Fin 2 => (t, dataset G0 t)) ⁻¹'
        {p : (ℝ × Fin 2) × (Fin 2 → ℝ) | p.1.2 = j ∧ p.2 ∈ A}) := hset_meas.preimage hmeas_pair
    have hcomp_meas : Measurable fun x => ENNReal.ofReal (βP (dataset G0 x) j) :=
      hofReal.comp hmeas_ds
    rw [hjl, Measure.map_apply hmeas_pair hset_meas, hml, setLIntegral_map hA hofReal hmeas_ds,
      htl, Measure.map_apply hm0 hpre_meas,
      setLIntegral_map (hA.preimage hmeas_ds) hcomp_meas hm0]
    rcases j with ⟨_ | _ | n, hj⟩
    · have hj0 : (⟨0, hj⟩ : Fin 2) = 0 := rfl; rw [hj0]
      have hpre_eq : (fun μ : ℝ => (μ, (0 : Fin 2))) ⁻¹'
          ((fun t : ℝ × Fin 2 => (t, dataset G0 t)) ⁻¹'
            {p : (ℝ × Fin 2) × (Fin 2 → ℝ) | p.1.2 = 0 ∧ p.2 ∈ A}) =
          (fun μ : ℝ => dataset G0 (μ, 0)) ⁻¹' A := by ext μ; simp
      rw [hpre_eq]
      have hset : Set.EqOn (fun x => ENNReal.ofReal (βP (dataset G0 (x, 0)) 0)) (fun _ => 1)
          ((fun μ : ℝ => (μ, (0 : Fin 2))) ⁻¹' (dataset G0 ⁻¹' A)) := by
        intro μ _; have hn : ¬ ((dataset G0 (μ, 0)) 0 = 0 ∧ 0 < (dataset G0 (μ, 0)) 1) := by
          simp [dataset_G0_apply]
        simp [βP, hn, e0]
      rw [setLIntegral_congr_fun ((hA.preimage hmeas_ds).preimage hm0) hset]; simp; rfl
    · have hj1 : (⟨1, hj⟩ : Fin 2) = 1 := rfl; rw [hj1]
      have hpre_eq : (fun μ : ℝ => (μ, (0 : Fin 2))) ⁻¹'
          ((fun t : ℝ × Fin 2 => (t, dataset G0 t)) ⁻¹'
            {p : (ℝ × Fin 2) × (Fin 2 → ℝ) | p.1.2 = 1 ∧ p.2 ∈ A}) = ∅ := by ext μ; simp
      rw [hpre_eq, measure_empty]
      have hset : Set.EqOn (fun x => ENNReal.ofReal (βP (dataset G0 (x, 0)) 1)) (fun _ => 0)
          ((fun μ : ℝ => (μ, (0 : Fin 2))) ⁻¹' (dataset G0 ⁻¹' A)) := by
        intro μ _; have hn : ¬ ((dataset G0 (μ, 0)) 0 = 0 ∧ 0 < (dataset G0 (μ, 0)) 1) := by
          simp [dataset_G0_apply]
        simp [βP, hn, e0]
      rw [setLIntegral_congr_fun ((hA.preimage hmeas_ds).preimage hm0) hset]; simp
    · omega
  · intro t ht
    have hnotin : dataset G0 t ∉ {m | ¬ (CanSend (dataset G0 t) m ∧
        ∀ m', CanSend (dataset G0 t) m' → postMean G0 βP m' ≤ postMean G0 βP m)} := by
      simp only [Set.mem_ofPred_eq, not_not]
      exact ⟨canSend_self_generic G0 t ht, hopt_P t ht⟩
    refine measure_mono_null (t := {dataset G0 t}ᶜ) (fun m hm hmeq => hnotin ?_) ?_
    · rw [Set.mem_singleton_iff] at hmeq; rwa [hmeq] at hm
    · rw [Kernel.deterministic_apply, Measure.dirac_apply' _ (measurableSet_singleton _).compl]; simp
  · intro t ht
    refine ⟨?_, ?_, fun _ => Kernel.deterministic_apply hmeas_ds t⟩
    · have hnotin : dataset G0 t ∉ (completeDatasets G0)ᶜ := by
        simp only [Set.mem_compl_iff, not_not, completeDatasets, Set.mem_ofPred_eq]
        exact ⟨t.1, ht, t.2, rfl⟩
      refine measure_mono_null (t := {dataset G0 t}ᶜ) (fun m hm hmeq => hnotin ?_) ?_
      · rw [Set.mem_singleton_iff] at hmeq; rwa [hmeq] at hm
      · rw [Kernel.deterministic_apply, Measure.dirac_apply' _ (measurableSet_singleton _).compl]; simp
    · intro hlt
      exfalso
      rw [outcomeAt_eq_of_generic G0 βP t ht (hopt_P t ht), postMean_βP] at hlt
      rcases t with ⟨μ, ⟨_ | _ | n, hj⟩⟩
      · have hj0 : (⟨0, hj⟩ : Fin 2) = 0 := rfl; rw [hj0] at hlt
        have hn : ¬ ((dataset G0 (μ, 0)) 0 = 0 ∧ 0 < (dataset G0 (μ, 0)) 1) := by
          simp [dataset_G0_apply]
        rw [if_neg hn] at hlt; simp [G0] at hlt
      · have hj1 : (⟨1, hj⟩ : Fin 2) = 1 := rfl; rw [hj1] at hlt
        change G0.θ 1 < if (dataset G0 (μ, 1) 0 = 0 ∧ 0 < dataset G0 (μ, 1) 1) then (1 : ℝ) else 0 at hlt
        by_cases hc : dataset G0 (μ, 1) 0 = 0 ∧ 0 < dataset G0 (μ, 1) 1
        · rw [if_pos hc] at hlt; norm_num [G0] at hlt
        · rw [if_neg hc] at hlt; norm_num [G0] at hlt
      · omega

private noncomputable def G11 : Game 2 (Option (pairArgmaxSet G0.f)) where
  θ := G0.θ
  θ_mono := G0.θ_mono
  prior := G0.prior
  prior_nonneg := G0.prior_nonneg
  prior_sum := G0.prior_sum
  f := mergeOutside G0.f (pairArgmaxSet G0.f)
  f_nonneg := by
    intro j o
    cases o with
    | none => exact Finset.sum_nonneg fun d _ => G0.f_nonneg j d
    | some s => exact G0.f_nonneg j s.1
  f_sum := by
    intro j
    rw [Fintype.sum_option]
    change (∑ d ∈ Finset.univ.filter (fun d => d ∉ pairArgmaxSet G0.f), G0.f j d) +
        ∑ s : pairArgmaxSet G0.f, G0.f j s.1 = 1
    have hsub : ∑ s : pairArgmaxSet G0.f, G0.f j s.1 =
        ∑ d ∈ Finset.univ.filter (fun d => d ∈ pairArgmaxSet G0.f), G0.f j d := by
      rw [← Finset.sum_subtype (Finset.univ.filter (fun d => d ∈ pairArgmaxSet G0.f))
        (by intro x; simp)]
    rw [hsub, add_comm, Finset.sum_filter_add_sum_filter_not]
    exact G0.f_sum j
  g := G0.g
  g_nonneg := G0.g_nonneg
  g_support := G0.g_support
  g_integrable := G0.g_integrable
  g_total := G0.g_total

end Counterexample11

theorem solution : ¬ (∀ {J : ℕ} {D : Type} [Fintype D] (G : Game J D) (hG : MainTextData G)
    (G' : Game J (Option (pairArgmaxSet G.f)))
    (hθ : G'.θ = G.θ) (hp : G'.prior = G.prior) (hg : G'.g = G.g)
    (hf : ∀ j o, G'.f j o = mergeOutside G.f (pairArgmaxSet G.f) j o)
    (σ : Kernel (ℝ × Fin J) (D → ℝ)) (β : (D → ℝ) → Fin J → ℝ) (hσ : IsImitationEq G σ β)
    (σ' : Kernel (ℝ × Fin J) (Option (pairArgmaxSet G.f) → ℝ))
    (β' : (Option (pairArgmaxSet G.f) → ℝ) → Fin J → ℝ) (hσ' : IsImitationEq G' σ' β'),
    ∀ j : Fin J, ∀ μ ∈ Set.Icc (0 : ℝ) 1, uhat G β j μ = uhat G' β' j μ) := by
  intro H
  have h := H G0 G0_mainText G11 rfl rfl rfl (fun _ _ => rfl)
    (Kernel.deterministic (dataset G0) (measurable_dataset_generic G0)) βP imitEq_P
    (Kernel.deterministic (dataset G11) (measurable_dataset_generic G11)) (fun _ => e0)
    (imitEq_e0_of_prior10 G11 rfl rfl rfl) 1 (1 / 2) (by norm_num)
  have h01 : dataset G0 (1 / 2, (1 : Fin 2)) 0 = 0 ∧ 0 < dataset G0 (1 / 2, (1 : Fin 2)) 1 := by
    simp [dataset_G0_apply]
  have hp : uhat G0 βP 1 (1 / 2) = 1 := by
    unfold uhat
    rw [outcomeAt_eq_of_generic G0 βP (1 / 2, 1) (by norm_num) (fun m' _ => by
      simp only [postMean_βP, if_pos h01]; split_ifs <;> norm_num)]
    rw [postMean_βP, if_pos h01]
  have hq : uhat G11 (fun _ => e0) 1 (1 / 2) = 0 := by
    unfold uhat
    have hpm0 : ∀ m : Option (pairArgmaxSet G0.f) → ℝ, postMean G11 (fun _ => e0) m = 0 := fun m => by
      simp [postMean, G11, G0, e0, Fin.sum_univ_two]
    rw [outcomeAt_eq_of_generic G11 (fun _ => e0) (1 / 2, 1) (by norm_num)
      (fun m' _ => by simp [hpm0])]
    exact hpm0 _
  rw [hp, hq] at h
  norm_num at h
