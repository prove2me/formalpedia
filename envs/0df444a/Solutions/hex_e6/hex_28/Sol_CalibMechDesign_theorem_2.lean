-- Prove2me | solution 1 for CalibMechDesign.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:10:27.61297+00:00
-- url     : https://prove2.me/submissions/330cb166-2596-4f87-b95e-7f2420d102ba

import Theorems.hex_be.hex_c6.Thm_CalibMechDesign_posteriorExperiment
open ProbabilityTheory MeasureTheory CalibMechDesign Finset
open scoped ENNReal

private def good {Ω Θ A : Type*} [Fintype Ω] [Fintype Θ] [Fintype A] (M : Model Ω Θ A)
    (μ : Ω → ℝ) (r : Θ → A → ℝ) := (∀ t, r t ∈ stdSimplex ℝ A) ∧ ICAt M μ r ∧ IRAt M μ r

private theorem goodSet {Ω Θ A X : Type*} [Fintype Ω] [Fintype Θ] [Fintype A]
    [MeasurableSpace X] (M : Model Ω Θ A) (μ : X → Ω → ℝ) (r : X → Θ → A → ℝ)
    (hm : Measurable μ) (hr : Measurable r) : MeasurableSet {x | good M (μ x) (r x)} := by
  unfold good ICAt IRAt
  simp only [Set.setOf_and,Set.setOf_forall]
  apply MeasurableSet.inter
  · exact MeasurableSet.iInter fun t => ((measurable_pi_apply t).comp hr) (isClosed_stdSimplex ℝ _).measurableSet
  · apply MeasurableSet.inter
    · exact MeasurableSet.iInter fun t => MeasurableSet.iInter fun b => measurableSet_le (by fun_prop) (by fun_prop)
    · exact MeasurableSet.iInter fun t => measurableSet_le (by fun_prop) (by fun_prop)

private theorem densityIntegral {X : Type*} [MeasurableSpace X] (ν τ : Measure X) (c : ℝ)
    (hc : 0 ≤ c) (q : X → ℝ) (hq : Measurable q) (hpos : ∀ x, 0 ≤ q x)
    (h : ∀ B, MeasurableSet B → ENNReal.ofReal c * ν B = ∫⁻ x in B, ENNReal.ofReal (q x) ∂τ)
    (g : X → ℝ) :
    c * ∫ x, g x ∂ν = ∫ x, q x * g x ∂τ := by
  have heq : ENNReal.ofReal c • ν = τ.withDensity (fun x => ENNReal.ofReal (q x)) := by
    ext B hB
    simpa [withDensity_apply _ hB] using h B hB
  have he := congrArg (fun m => ∫ x, g x ∂m) heq
  rw [integral_withDensity_eq_integral_toReal_smul (f := fun x => ENNReal.ofReal (q x)) (ENNReal.measurable_ofReal.comp hq) (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top) g] at he
  simpa [integral_smul_measure, ENNReal.toReal_ofReal hc, integral_withDensity_eq_integral_toReal_smul
    (ENNReal.measurable_ofReal.comp hq) (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top) g,
    ENNReal.toReal_ofReal (hpos _),smul_eq_mul] using he

private theorem towerPair {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] (τ : Measure X) [IsFiniteMeasure τ] (T : X → Y) (hT : Measurable T)
    (g : Y × X → ℝ) (hg : Measurable g) (hi : Integrable (fun x => g (T x,x)) τ) :
    ∫ y, ∫ x, g (y,x) ∂condDistrib id T τ y ∂τ.map T = ∫ x, g (T x,x) ∂τ := by
  have hpair : Measurable (fun x => (T x,x)) := hT.prodMk measurable_id
  have he := compProd_map_condDistrib (mβ := inferInstance) (X := T) (μ := τ) (Y := id) aemeasurable_id
  have hi' : Integrable g ((τ.map T) ⊗ₘ condDistrib id T τ) := by
    rw [he]
    exact (integrable_map_measure hg.aestronglyMeasurable hpair.aemeasurable).2 hi
  rw [← Measure.integral_compProd hi',he]
  exact integral_map hpair.aemeasurable hg.aestronglyMeasurable

private theorem transferAE {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] (τ : Measure X) [IsFiniteMeasure τ] (T : X → Y) (hT : Measurable T)
    (P : Y × X → Prop) (hm : MeasurableSet {z | P z}) (h : ∀ᵐ x ∂τ, P (T x,x)) :
    ∀ᵐ y ∂τ.map T, ∀ᵐ x ∂condDistrib id T τ y, P (y,x) := by
  apply (Measure.ae_compProd_iff hm).mp
  rw [compProd_map_condDistrib (Y := id) aemeasurable_id]
  exact (ae_map_iff (hT.prodMk measurable_id).aemeasurable hm).mpr h

private theorem averageRows {Ω Θ A X : Type*} [Fintype Ω] [Fintype Θ] [Fintype A]
    [MeasurableSpace X] (M : Model Ω Θ A) (μ : Ω → ℝ) (ν : Measure X)
    [IsProbabilityMeasure ν] (r : X → Θ → A → ℝ) (hm : ∀ t a, Measurable (fun x => r x t a))
    (h : ∀ᵐ x ∂ν, (∀ t, r x t ∈ stdSimplex ℝ A) ∧ ICAt M μ (r x) ∧ IRAt M μ (r x)) :
    let R := fun t a => ∫ x, r x t a ∂ν
    (∀ t, R t ∈ stdSimplex ℝ A) ∧ ICAt M μ R ∧ IRAt M μ R := by
  dsimp only
  have hi (t a) : Integrable (fun x => r x t a) ν := by
    apply Integrable.of_bound (hm t a).aestronglyMeasurable 1
    filter_upwards [h] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg ((hx.1 t).1 a)]
    exact (stdSimplex_subset_Icc ℝ (hx.1 t)).2 a
  have iden (t b : Θ) :
      (∑ ω, μ ω * M.f ω t * ∑ a, (∫ x, r x b a ∂ν) * M.u a t ω) =
      ∫ x, ∑ ω, μ ω * M.f ω t * ∑ a, r x b a * M.u a t ω ∂ν := by
    have hh (ω) := integrable_finsetSum univ (fun a _ => (hi b a).mul_const (M.u a t ω))
    simp only [integral_finsetSum _ (fun ω _ => (hh ω).const_mul (μ ω * M.f ω t)),
      integral_const_mul, integral_finsetSum _ (fun a _ => (hi b a).mul_const _),integral_mul_const]
  have hint (t b : Θ) : Integrable (fun x => ∑ ω, μ ω * M.f ω t * ∑ a, r x b a * M.u a t ω) ν :=
    integrable_finsetSum _ fun ω _ => (integrable_finsetSum _ fun a _ =>
      (hi b a).mul_const (M.u a t ω)).const_mul _
  refine ⟨fun t => ⟨fun a => integral_nonneg_of_ae (h.mono fun x hx => (hx.1 t).1 a), ?_⟩, ?_, ?_⟩
  · rw [← integral_finsetSum _ (fun a _ => hi t a)]
    simpa using integral_congr_ae (h.mono fun x hx => (hx.1 t).2)
  · intro t b
    rw [iden,iden]
    exact integral_mono_ae (hint t b) (hint t t) (h.mono fun x hx => hx.2.1 t b)
  · intro t
    rw [iden]
    simpa using integral_mono_ae (integrable_const _) (hint t t) (h.mono fun x hx => hx.2.2 t)

private theorem forward {Ω Θ A : Type*} [Fintype Ω] [Fintype Θ] [Fintype A] (M : Model Ω Θ A)
    (v : A → Θ → Ω → ℝ) (hv : CalibImplementable M v) : TwoStageImplementable M v := by
  classical
  obtain ⟨φ,hφ,⟨T,hT,hic⟩,rfl⟩ := hv
  let π := calibSignal φ
  have hπ (ω) : Measurable (π ω) := measurable_pi_lambda _ fun t => measurable_pi_lambda _ fun a => hφ.2 t ω a
  let τ := signalDist M.μ0 π
  have hτfin (i : Ω) : IsFiniteMeasure (ENNReal.ofReal (M.μ0 i) • (volume : Measure unitInterval).map (π i)) := by
    constructor; simp [Measure.map_apply (hπ i) MeasurableSet.univ]
  have : IsFiniteMeasure τ := by dsimp [τ,signalDist]; infer_instance
  let β := fun ω => (volume : Measure unitInterval).map (T ∘ π ω)
  obtain ⟨hβ,hdist,hbp⟩ := posteriorExperiment M.μ0 π T hπ hT
  change beliefDist M.μ0 β = τ.map T at hdist
  have hall : ∀ᵐ x ∂τ, good M (T x).val x := by
    apply ae_finsetSum_measure_iff.mpr
    intro ω _
    by_cases hp : 0 < M.μ0 ω
    · apply Measure.ae_smul_measure
      apply (ae_map_iff (hπ ω).aemeasurable (goodSet M _ _ (measurable_subtype_coe.comp hT.1) measurable_id)).2
      filter_upwards [hic ω hp] with ε he using ⟨fun t => hφ.1 t ω ε,he⟩
    · simp [ENNReal.ofReal_of_nonpos (le_of_not_gt hp)]
  let κ := condDistrib id T τ
  let R (μ : Belief Ω) (t : Θ) (a : A) := ∫ x, x t a ∂κ μ
  have hcoords (t : Θ) (a : A) : Measurable (fun x : Θ → A → ℝ => x t a) :=
    (measurable_pi_apply a).comp (measurable_pi_apply t)
  have hmR : Measurable R := measurable_pi_lambda _ fun t => measurable_pi_lambda _ fun a =>
    ((hcoords t a).stronglyMeasurable.integral_kernel (κ := κ)).measurable
  have hgood := transferAE τ T hT.1 (fun z => good M z.1.val z.2)
    (goodSet M _ _ (measurable_subtype_coe.comp measurable_fst) measurable_snd) hall
  have hR : ∀ᵐ μ ∂τ.map T, good M μ.val (R μ) := by
    filter_upwards [hgood] with μ hμ
    exact averageRows M _ (κ μ) id hcoords hμ
  let r0 : Θ → A → ℝ := fun _ a => if a = M.a0 then 1 else 0
  have hr0 (μ : Belief Ω) : good M μ.val r0 := by
    refine ⟨fun t => ⟨fun a => by dsimp [r0]; positivity, by simp [r0]⟩, fun t b => le_rfl, fun t => ?_⟩
    simp [r0,ite_mul]
  let V := {μ : Belief Ω | good M μ.val (R μ)}
  let r := V.piecewise R (fun _ => r0)
  have hV : MeasurableSet V := goodSet M _ _ measurable_subtype_coe hmR
  have hmr : Measurable r := hmR.piecewise hV measurable_const
  have hr (μ : Belief Ω) : good M μ.val (r μ) := by
    by_cases h : μ ∈ V
    · rw [show r μ = R μ from Set.piecewise_eq_of_mem _ _ _ h]; exact h
    · simpa [r,Set.piecewise,h] using hr0 μ
  refine ⟨β,fun t μ => r μ t, ⟨hβ,hbp,⟨fun t μ => (hr μ).1 t,fun t a => (hcoords t a).comp hmr⟩,
    fun μ _ => (hr μ).2⟩, ?_⟩
  funext a t ω
  have hs := densityIntegral ((volume : Measure unitInterval).map (π ω)) τ (M.μ0 ω) (M.μ0_mem.1 ω) (fun x => (T x).val ω)
    ((measurable_pi_apply ω).comp (measurable_subtype_coe.comp hT.1)) (fun x => (T x).property.1 _)
    (fun B hB => by rw [Measure.map_apply (hπ ω) hB]; exact hT.2 ω B hB) (fun x => x t a)
  have hb := densityIntegral (β ω) (beliefDist M.μ0 β) (M.μ0 ω) (M.μ0_mem.1 ω)
    (fun μ => μ.val ω) ((measurable_pi_apply ω).comp measurable_subtype_coe) (fun μ => μ.property.1 _)
    (hbp ω) (fun μ => r μ t a)
  rw [hdist] at hb
  have ht := towerPair τ T hT.1 (fun z => z.1.val ω * z.2 t a)
    (by exact (((measurable_pi_apply ω).comp measurable_subtype_coe).comp measurable_fst).mul ((hcoords t a).comp measurable_snd))
    (by
      apply Integrable.of_bound ((((measurable_pi_apply ω).comp (measurable_subtype_coe.comp hT.1)).mul (hcoords t a)).aestronglyMeasurable) 1
      filter_upwards [hall] with x hx
      change ‖(T x).val ω * x t a‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ((T x).property.1 _) ((hx.1 t).1 _))]
      exact mul_le_one₀ ((stdSimplex_subset_Icc ℝ (T x).property).2 _) ((hx.1 t).1 _) ((stdSimplex_subset_Icc ℝ (hx.1 t)).2 _))
  simp only [integral_const_mul] at ht
  have he : (∫ μ, μ.val ω * r μ t a ∂τ.map T) = ∫ μ, μ.val ω * R μ t a ∂τ.map T := by
    apply integral_congr_ae
    filter_upwards [hR] with μ h
    simp [r,Set.piecewise,show μ ∈ V from h]
  rw [he,ht] at hb
  rw [integral_map (hπ ω).aemeasurable (hcoords t a).aestronglyMeasurable] at hs
  have hfinal := hs.trans hb.symm
  change M.μ0 ω * M.f ω t * _ = M.μ0 ω * M.f ω t * _
  rw [mul_right_comm (M.μ0 ω) (M.f ω t),mul_right_comm (M.μ0 ω) (M.f ω t)]
  exact congrArg (fun z => z * M.f ω t) hfinal

private theorem backwardDir {Ω Θ A : Type*} [Fintype Ω] [Fintype Θ] [Fintype A] (M : Model Ω Θ A)
    (v : A → Θ → Ω → ℝ) (hv : TwoStageImplementable M v) : CalibImplementable M v := by
  classical
  obtain ⟨β,α,⟨hβ,hbp,hα,hic⟩,rfl⟩ := hv
  have : Nonempty (Belief Ω) := ⟨⟨M.μ0,M.μ0_mem⟩⟩
  have hprob (ω : Ω) : IsProbabilityMeasure (β ω) := hβ ω
  have drawEx (ω : Ω) : ∃ f : unitInterval → Belief Ω, Measurable f ∧ volume.map f = β ω := (β ω).exists_measurable_map_eq
  choose draw hd hmap using drawEx
  let S (μ : Belief Ω) := fun t => α t μ
  have hS : Measurable S := measurable_pi_lambda _ fun t => measurable_pi_lambda _ fun a => hα.2 t a
  let φ := fun t ω (ε : unitInterval) => α t (draw ω ε)
  let π := calibSignal φ
  have hπ (ω) : Measurable (π ω) := hS.comp (hd ω)
  let τ := beliefDist M.μ0 β
  have hfin (i : Ω) : IsFiniteMeasure (ENNReal.ofReal (M.μ0 i) • β i) := by constructor; simp
  have : IsFiniteMeasure τ := by dsimp [τ,beliefDist]; infer_instance
  have hmap' (ω) : (volume : Measure unitInterval).map (π ω) = (β ω).map S := by
    rw [← hmap ω, Measure.map_map hS (hd ω)]; rfl
  have hdist : signalDist M.μ0 π = τ.map S := by
    ext B hB
    simp [signalDist,τ,beliefDist,Measure.map_apply hS hB,Measure.finsetSum_apply,hmap']
  let κ := condDistrib id S τ
  have coord (ω : Ω) : Measurable (fun μ : Belief Ω => μ.val ω) :=
    (measurable_pi_apply ω).comp measurable_subtype_coe
  have hi (ω : Ω) (s) : Integrable (fun μ : Belief Ω => μ.val ω) (κ s) := by
    apply Integrable.of_bound (coord ω).aestronglyMeasurable 1
    filter_upwards with μ
    rw [Real.norm_eq_abs,abs_of_nonneg (μ.property.1 _)]
    exact (stdSimplex_subset_Icc ℝ μ.property).2 _
  let q (s) (ω : Ω) := ∫ μ : Belief Ω, μ.val ω ∂κ s
  have hq (s) : q s ∈ stdSimplex ℝ Ω := by
    refine ⟨fun ω => integral_nonneg fun μ => μ.property.1 _, ?_⟩
    dsimp [q]; rw [← integral_finsetSum _ (fun ω _ => hi ω s)]
    simp only [fun μ : Belief Ω => μ.property.2,integral_const,probReal_univ,one_smul]
  let T (s) : Belief Ω := ⟨q s,hq s⟩
  have hT : Measurable T := (measurable_pi_lambda _ fun ω =>
    ((coord ω).stronglyMeasurable.integral_kernel (κ := κ)).measurable).subtype_mk
  have post : IsPosteriorMap M.μ0 π T := by
    refine ⟨hT,?_⟩
    intro ω B hB
    rw [← Measure.map_apply (hπ ω) hB,hmap',Measure.map_apply hS hB,hbp ω _ (hS hB),hdist]
    let g : (Θ → A → ℝ) × Belief Ω → ℝ≥0∞ := fun z => ENNReal.ofReal (z.2.val ω)
    have hg : Measurable g := (ENNReal.measurable_ofReal.comp (coord ω)).comp measurable_snd
    have eq := Measure.setLIntegral_compProd (μ := τ.map S) (κ := κ) hg hB MeasurableSet.univ
    rw [show ((τ.map S) ⊗ₘ κ) = τ.map (fun μ => (S μ,μ)) from compProd_map_condDistrib (Y := id) aemeasurable_id,
      setLIntegral_map (g := fun μ => (S μ,μ)) (hB.prod MeasurableSet.univ) hg (hS.prodMk measurable_id)] at eq
    have hevent : (fun μ => (S μ,μ)) ⁻¹' (B ×ˢ (Set.univ : Set (Belief Ω))) = S ⁻¹' B := by ext; simp
    simp only [hevent,
      Measure.restrict_univ] at eq
    refine eq.trans ?_
    apply lintegral_congr
    intro s
    exact (ofReal_integral_eq_lintegral_ofReal (hi ω s) (Filter.Eventually.of_forall fun μ => μ.property.1 ω)).symm
  have hgood : ∀ᵐ μ ∂τ, good M μ.val (S μ) := by
    filter_upwards [Measure.support_mem_ae (μ := τ)] with μ h
    exact ⟨fun t => hα.1 t μ,hic μ h⟩
  have hdis := transferAE τ S hS (fun z => good M z.2.val z.1)
    (goodSet M _ _ (measurable_subtype_coe.comp measurable_snd) measurable_fst) hgood
  have hcal : ∀ᵐ s ∂τ.map S, ICAt M (T s).val s ∧ IRAt M (T s).val s := by
    filter_upwards [hdis] with s hs
    have iden (c : Ω → ℝ) : (∑ ω, (T s).val ω * c ω) = ∫ μ : Belief Ω, ∑ ω, μ.val ω * c ω ∂κ s := by
      simp only [T,q,integral_finsetSum _ (fun ω _ => (hi ω s).mul_const (c ω)),integral_mul_const]
    have hint (c : Ω → ℝ) : Integrable (fun μ : Belief Ω => ∑ ω, μ.val ω * c ω) (κ s) :=
      integrable_finsetSum _ fun ω _ => (hi ω s).mul_const _
    constructor
    · intro t b
      simp_rw [mul_assoc,iden]
      apply integral_mono_ae (hint _) (hint _)
      filter_upwards [hs] with μ h using by simpa only [mul_assoc] using h.2.1 t b
    · intro t
      simp_rw [mul_assoc,iden]
      apply integral_mono_ae (hint _) (hint _)
      filter_upwards [hs] with μ h using by simpa only [mul_assoc] using h.2.2 t
  refine ⟨φ,⟨fun t ω ε => hα.1 t _,fun t ω a => (hα.2 t a).comp (hd ω)⟩,⟨T,post,?_⟩,?_⟩
  · intro ω hp
    rw [← hdist] at hcal
    have hc := ae_finsetSum_measure_iff.mp hcal ω (mem_univ _)
    apply ae_of_ae_map (p := fun s => ICAt M (T s).val s ∧ IRAt M (T s).val s) (hπ ω).aemeasurable
    simpa only [ae_iff, Measure.smul_apply, smul_eq_mul, mul_eq_zero, (ENNReal.ofReal_pos.mpr hp).ne', false_or] using hc
  · funext a t ω
    unfold twoStageOutcome calibOutcome
    rw [← hmap ω,integral_map (hd ω).aemeasurable (hα.2 t a).aestronglyMeasurable]

theorem solution {Ω Θ A : Type*} [Fintype Ω] [Fintype Θ] [Fintype A] (M : Model Ω Θ A)
    (ϑ : A → Θ → Ω → ℝ) : CalibImplementable M ϑ ↔ TwoStageImplementable M ϑ :=
  ⟨forward M ϑ, backwardDir M ϑ⟩
