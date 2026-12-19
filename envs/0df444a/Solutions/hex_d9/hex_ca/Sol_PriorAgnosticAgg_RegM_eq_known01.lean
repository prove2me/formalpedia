-- Prove2me | solution 1 for PriorAgnosticAgg.RegM_eq_known01
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T14:49:26.571941+00:00
-- url     : https://prove2.me/submissions/3e19655d-103e-4c4f-bc57-50bc7108779b

import Mathlib
import Definitions.hex_c1.hex_6c.Def_PriorAgnosticAgg_MarginalAgg
import Theorems.hex_cb.hex_c1.Thm_PriorAgnosticAgg_lemma_2_1

universe u

open MeasureTheory Set
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false

namespace PriorAgnosticAgg

namespace Mix

variable {X : Type*} [MeasurableSpace X]

/-- state `true` with probability `β x`, `false` otherwise, signals `x ∼ ν` -/
noncomputable def mix (ν : Measure X) (β : X → ℝ) : Measure (Bool × X) :=
  (ν.withDensity (fun x => ENNReal.ofReal (β x))).map (fun x => (true, x)) +
  (ν.withDensity (fun x => ENNReal.ofReal (1 - β x))).map (fun x => (false, x))

lemma mt : Measurable (fun x : X => ((true, x) : Bool × X)) := measurable_const.prodMk measurable_id
lemma mf : Measurable (fun x : X => ((false, x) : Bool × X)) := measurable_const.prodMk measurable_id

variable (ν : Measure X) [IsProbabilityMeasure ν] (β : X → ℝ) (hβ : Measurable β)
  (hβI : ∀ x, β x ∈ Icc (0:ℝ) 1)
include hβ hβI


lemma wd_le₁ : ν.withDensity (fun x => ENNReal.ofReal (β x)) ≤ ν := by
  have := withDensity_mono (μ := ν) (f := fun x => ENNReal.ofReal (β x)) (g := fun _ => 1)
    (Filter.Eventually.of_forall fun x => by simpa using (hβI x).2)
  simpa using this

lemma wd_le₀ : ν.withDensity (fun x => ENNReal.ofReal (1 - β x)) ≤ ν := by
  have := withDensity_mono (μ := ν) (f := fun x => ENNReal.ofReal (1 - β x)) (g := fun _ => 1)
    (Filter.Eventually.of_forall fun x => by simp; linarith [(hβI x).1])
  simpa using this

lemma wd_add : ν.withDensity (fun x => ENNReal.ofReal (β x)) +
    ν.withDensity (fun x => ENNReal.ofReal (1 - β x)) = ν := by
  rw [← withDensity_add_left (hβ.ennreal_ofReal)]
  have : (fun x => ENNReal.ofReal (β x)) + (fun x => ENNReal.ofReal (1 - β x)) = fun _ => 1 := by
    funext x; simp only [Pi.add_apply]
    rw [← ENNReal.ofReal_add (hβI x).1 (by linarith [(hβI x).2])]; simp
  rw [this]; exact withDensity_one

lemma map_snd_mix : (mix ν β).map Prod.snd = ν := by
  unfold mix
  rw [Measure.map_add _ _ measurable_snd, Measure.map_map measurable_snd mt,
    Measure.map_map measurable_snd mf]
  have e1 : (Prod.snd ∘ fun x : X => ((true, x) : Bool × X)) = id := rfl
  have e0 : (Prod.snd ∘ fun x : X => ((false, x) : Bool × X)) = id := rfl
  rw [e1, e0, Measure.map_id, Measure.map_id, wd_add ν β hβ hβI]

lemma mix_univ : mix ν β univ = 1 := by
  have h := congrArg (fun m : Measure X => m univ) (map_snd_mix ν β hβ hβI)
  rw [Measure.map_apply measurable_snd MeasurableSet.univ] at h
  simpa using h

lemma isProb_mix : IsProbabilityMeasure (mix ν β) := ⟨mix_univ ν β hβ hβI⟩

lemma integral_mix (h : Bool × X → ℝ) (hh : Measurable h) (C : ℝ) (hC : ∀ q, |h q| ≤ C) :
    ∫ q, h q ∂(mix ν β) = ∫ x, (β x * h (true, x) + (1 - β x) * h (false, x)) ∂ν := by
  have bnd : ∀ (m : Measure (Bool × X)) [IsFiniteMeasure m], Integrable h m := fun m _ =>
    Integrable.of_bound hh.aestronglyMeasurable C (Filter.Eventually.of_forall fun q => by
      rw [Real.norm_eq_abs]; exact hC q)
  have fin1 : IsFiniteMeasure ((ν.withDensity (fun x => ENNReal.ofReal (β x))).map
      (fun x => ((true, x) : Bool × X))) := by
    have : IsFiniteMeasure (ν.withDensity (fun x => ENNReal.ofReal (β x))) :=
      isFiniteMeasure_of_le ν (wd_le₁ ν β hβ hβI)
    infer_instance
  have fin0 : IsFiniteMeasure ((ν.withDensity (fun x => ENNReal.ofReal (1 - β x))).map
      (fun x => ((false, x) : Bool × X))) := by
    have : IsFiniteMeasure (ν.withDensity (fun x => ENNReal.ofReal (1 - β x))) :=
      isFiniteMeasure_of_le ν (wd_le₀ ν β hβ hβI)
    infer_instance
  unfold mix
  rw [integral_add_measure (bnd _) (bnd _),
    integral_map mt.aemeasurable hh.aestronglyMeasurable,
    integral_map mf.aemeasurable hh.aestronglyMeasurable]
  have m1 : Measurable (fun x => (β x).toNNReal) := hβ.real_toNNReal
  have m0 : Measurable (fun x => (1 - β x).toNNReal) := (measurable_const.sub hβ).real_toNNReal
  have i1 := integral_withDensity_eq_integral_smul (μ := ν) m1 (fun x => h (true, x))
  have i0 := integral_withDensity_eq_integral_smul (μ := ν) m0 (fun x => h (false, x))
  simp only [ENNReal.ofReal] at *
  rw [i1, i0]
  have hb1 : Integrable (fun x => β x * h (true, x)) ν :=
    Integrable.of_bound (hβ.mul (hh.comp mt)).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hβI x).1]
        have := hC (true, x); have := abs_nonneg (h (true, x))
        nlinarith [(hβI x).1, (hβI x).2])
  have hb0 : Integrable (fun x => (1 - β x) * h (false, x)) ν :=
    Integrable.of_bound ((measurable_const.sub hβ).mul (hh.comp mf)).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith [(hβI x).2] : (0:ℝ) ≤ 1 - β x)]
        have := hC (false, x); have := abs_nonneg (h (false, x))
        nlinarith [(hβI x).1, (hβI x).2])
  have e1 : ∫ x, (β x).toNNReal • h (true, x) ∂ν = ∫ x, β x * h (true, x) ∂ν := by
    congr 1; funext x; rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hβI x).1]
  have e0 : ∫ x, (1 - β x).toNNReal • h (false, x) ∂ν = ∫ x, (1 - β x) * h (false, x) ∂ν := by
    congr 1; funext x
    rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (by linarith [(hβI x).2])]
  rw [e1, e0, ← integral_add hb1 hb0]

end Mix

namespace Instance
variable (I : Instance.{u})

lemma theta_mem (p : Bool × I.S₁ × I.S₂) : I.theta p ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨h0, h12, h1⟩ := I.hθ
  unfold theta stateVal; split_ifs <;> constructor <;> linarith

lemma measurable_theta : Measurable I.theta := by
  unfold theta stateVal
  exact (Measurable.of_discrete (f := fun b : Bool => if b then I.θ₂ else I.θ₁)).comp measurable_fst

lemma integrable_theta : Integrable I.theta I.law :=
  Integrable.of_bound I.measurable_theta.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun p => by
      have := I.theta_mem p; rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [this.1, this.2])

lemma sigma₁_le : I.sigma₁ ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂)) :=
  (measurable_fst.comp measurable_snd).comap_le
lemma sigma₂_le : I.sigma₂ ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂)) :=
  (measurable_snd.comp measurable_snd).comap_le
lemma sigma₁₂_le : I.sigma₁₂ ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂)) :=
  measurable_snd.comap_le
lemma sigma₁_le_sigma₁₂ : I.sigma₁ ≤ I.sigma₁₂ := by
  show MeasurableSpace.comap ((fun q : I.S₁ × I.S₂ => q.1) ∘ (fun p : Bool × I.S₁ × I.S₂ => p.2)) _ ≤ _
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono measurable_fst.comap_le
lemma sigma₂_le_sigma₁₂ : I.sigma₂ ≤ I.sigma₁₂ := by
  show MeasurableSpace.comap ((fun q : I.S₁ × I.S₂ => q.2) ∘ (fun p : Bool × I.S₁ × I.S₂ => p.2)) _ ≤ _
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono measurable_snd.comap_le

/-- conditional expectations of `θ` lie in `[0,1]` a.e. -/
lemma condExp_theta_mem (m : MeasurableSpace (Bool × I.S₁ × I.S₂))
    (hm : m ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂))) :
    ∀ᵐ p ∂I.law, condExp m I.law I.theta p ∈ Set.Icc (0:ℝ) 1 := by
  have h0 : 0 ≤ᵐ[I.law] condExp m I.law I.theta :=
    condExp_nonneg (Filter.Eventually.of_forall fun p => (I.theta_mem p).1)
  have h1 : condExp m I.law I.theta ≤ᵐ[I.law] condExp m I.law (fun _ => (1:ℝ)) :=
    condExp_mono I.integrable_theta (integrable_const _)
      (Filter.Eventually.of_forall fun p => (I.theta_mem p).2)
  rw [condExp_const (μ := I.law) hm] at h1
  filter_upwards [h0, h1] with p hp0 hp1 using ⟨hp0, hp1⟩


/-- conditional expectations of `[0,1]`-valued measurable functions lie in `[0,1]` a.e. -/
lemma condExp_mem_Icc (m : MeasurableSpace (Bool × I.S₁ × I.S₂))
    (hm : m ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂)))
    (g : Bool × I.S₁ × I.S₂ → ℝ)
    (hgm : @Measurable _ _ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂)) _ g) (hg : ∀ p, g p ∈ Icc (0:ℝ) 1) :
    ∀ᵐ p ∂I.law, condExp m I.law g p ∈ Icc (0:ℝ) 1 := by
  have hgi : Integrable g I.law := Integrable.of_bound hgm.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [(hg p).1, (hg p).2])
  have h0 : 0 ≤ᵐ[I.law] condExp m I.law g :=
    condExp_nonneg (Filter.Eventually.of_forall fun p => (hg p).1)
  have h1 : condExp m I.law g ≤ᵐ[I.law] condExp m I.law (fun _ => (1:ℝ)) :=
    condExp_mono hgi (integrable_const _) (Filter.Eventually.of_forall fun p => (hg p).2)
  rw [condExp_const (μ := I.law) hm] at h1
  filter_upwards [h0, h1] with p hp0 hp1 using ⟨hp0, hp1⟩

/-- the event `θ = θ₂` -/
def highSet : Set (Bool × I.S₁ × I.S₂) := {p | p.1 = true}

lemma measurableSet_highSet : MeasurableSet I.highSet :=
  measurable_fst (measurableSet_singleton true)

lemma highInd_eq : I.highInd = I.highSet.indicator 1 := by
  funext p; unfold highInd highSet; by_cases h : p.1 = true <;> simp [h]

lemma measurable_highInd : Measurable I.highInd := by
  rw [highInd_eq]; exact measurable_one.indicator I.measurableSet_highSet

lemma highInd_mem (p : Bool × I.S₁ × I.S₂) : I.highInd p ∈ Icc (0:ℝ) 1 := by
  unfold highInd; split_ifs <;> norm_num

lemma integrable_highInd : Integrable I.highInd I.law :=
  Integrable.of_bound I.measurable_highInd.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [(I.highInd_mem p).1, (I.highInd_mem p).2])


lemma theta_eq : I.theta = fun p => I.θ₁ + (I.θ₂ - I.θ₁) * I.highInd p := by
  funext p; unfold theta stateVal highInd; split_ifs <;> ring

lemma condExp_theta (m : MeasurableSpace (Bool × I.S₁ × I.S₂))
    (hm : m ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂))) :
    condExp m I.law I.theta =ᵐ[I.law]
      fun p => I.θ₁ + (I.θ₂ - I.θ₁) * condExp m I.law I.highInd p := by
  rw [theta_eq]
  have e1 := condExp_add (m := m) (μ := I.law) (integrable_const I.θ₁)
    (I.integrable_highInd.const_mul (I.θ₂ - I.θ₁))
  have e2 := condExp_smul (m := m) (μ := I.law) (I.θ₂ - I.θ₁) I.highInd
  rw [condExp_const hm] at e1
  filter_upwards [e1, e2] with p hp1 hp2
  have : (fun p => I.θ₁ + (I.θ₂ - I.θ₁) * I.highInd p)
      = (fun _ => I.θ₁) + (fun p => (I.θ₂ - I.θ₁) * I.highInd p) := rfl
  rw [this, hp1]
  have : (fun p => (I.θ₂ - I.θ₁) * I.highInd p) = (I.θ₂ - I.θ₁) • I.highInd := rfl
  simp only [Pi.add_apply, this, hp2, Pi.smul_apply, smul_eq_mul]


lemma bdd_of_mem {f : Bool × I.S₁ × I.S₂ → ℝ} (h : ∀ᵐ p ∂I.law, f p ∈ Icc (0:ℝ) 1) :
    ∀ᵐ p ∂I.law, ‖f p‖ ≤ 1 := by
  filter_upwards [h] with p hp
  rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hp.1, hp.2]

lemma int_of_mem {f : Bool × I.S₁ × I.S₂ → ℝ} (hf : AEStronglyMeasurable f I.law)
    (h : ∀ᵐ p ∂I.law, f p ∈ Icc (0:ℝ) 1) : Integrable f I.law :=
  Integrable.of_bound hf 1 (I.bdd_of_mem h)

lemma exists_factor {T : Type*} [mT : MeasurableSpace T] (g : Bool × I.S₁ × I.S₂ → T)
    (hg : Measurable g) :
    ∃ r : T → ℝ, Measurable r ∧ (∀ t, r t ∈ Icc (0:ℝ) 1) ∧
      condExp (MeasurableSpace.comap g mT) I.law I.theta =ᵐ[I.law] fun p => r (g p) := by
  have hsm : StronglyMeasurable[MeasurableSpace.comap g mT]
      (condExp (MeasurableSpace.comap g mT) I.law I.theta) := stronglyMeasurable_condExp
  obtain ⟨ψ, hψ, hψeq⟩ := hsm.exists_eq_measurable_comp
  refine ⟨fun t => max 0 (min 1 (ψ t)), (measurable_const.max (measurable_const.min hψ.measurable)),
    fun t => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, ?_⟩
  filter_upwards [I.condExp_theta_mem _ hg.comap_le] with p hp
  have : condExp (MeasurableSpace.comap g mT) I.law I.theta p = ψ (g p) := congrFun hψeq p
  rw [this] at hp ⊢
  simp [min_eq_right hp.2, max_eq_right hp.1]

/-- the law of the signal profile -/
noncomputable def sigLaw : Measure (I.S₁ × I.S₂) := I.law.map Prod.snd

instance : IsProbabilityMeasure I.sigLaw :=
  ⟨by unfold sigLaw; rw [Measure.map_apply measurable_snd MeasurableSet.univ]; simp⟩

/-- a measurable version of the omniscient forecast as a function of the signals -/
noncomputable def betaF : I.S₁ × I.S₂ → ℝ :=
  Classical.choose (I.exists_factor (fun p => p.2) measurable_snd)

lemma betaF_spec : Measurable I.betaF ∧ (∀ t, I.betaF t ∈ Icc (0:ℝ) 1) ∧
    condExp I.sigma₁₂ I.law I.theta =ᵐ[I.law] fun p => I.betaF p.2 :=
  Classical.choose_spec (I.exists_factor (fun p => p.2) measurable_snd)

/-- The relabelled instance: same signals, state space `{0,1}`, and `Pr[θ = 1 | s] = f^Bayes(s)`. -/
noncomputable def relabel : Instance.{u} where
  θ₁ := 0
  θ₂ := 1
  hθ := ⟨le_rfl, zero_le_one, le_rfl⟩
  S₁ := I.S₁
  S₂ := I.S₂
  law := Mix.mix I.sigLaw I.betaF
  isProb := Mix.isProb_mix I.sigLaw I.betaF I.betaF_spec.1 I.betaF_spec.2.1


/-- the raw law of the relabelled instance -/
noncomputable abbrev μJ : Measure (Bool × I.S₁ × I.S₂) := Mix.mix I.sigLaw I.betaF

instance : IsProbabilityMeasure I.μJ := Mix.isProb_mix I.sigLaw I.betaF I.betaF_spec.1 I.betaF_spec.2.1

/-- the raw state of the relabelled instance -/
def θJ (q : Bool × I.S₁ × I.S₂) : ℝ := if q.1 then 1 else 0

lemma measurable_θJ : Measurable I.θJ :=
  (Measurable.of_discrete (f := fun b : Bool => if b then (1:ℝ) else 0)).comp measurable_fst

/-- integrals of functions of the signals agree -/
lemma relabel_int_sig (F : I.S₁ × I.S₂ → ℝ) (hF : Measurable F) (C : ℝ) (hC : ∀ x, |F x| ≤ C) :
    ∫ q, F q.2 ∂I.μJ = ∫ p, F p.2 ∂I.law := by
  rw [Mix.integral_mix I.sigLaw I.betaF I.betaF_spec.1 I.betaF_spec.2.1 (fun q => F q.2)
    (hF.comp measurable_snd) C (fun q => hC q.2)]
  have : (fun x => I.betaF x * F x + (1 - I.betaF x) * F x) = F := by funext x; ring
  simp only [this]
  unfold sigLaw
  rw [integral_map measurable_snd.aemeasurable hF.aestronglyMeasurable]

/-- integrals of (high-state indicator) × (function of the signals) -/
lemma relabel_int_high (F : I.S₁ × I.S₂ → ℝ) (hF : Measurable F) (C : ℝ) (hC : ∀ x, |F x| ≤ C) :
    ∫ q, F q.2 * I.θJ q ∂I.μJ = ∫ p, F p.2 * I.betaF p.2 ∂I.law := by
  have hm : Measurable (fun q : Bool × I.S₁ × I.S₂ => F q.2 * I.θJ q) :=
    (hF.comp measurable_snd).mul I.measurable_θJ
  rw [Mix.integral_mix I.sigLaw I.betaF I.betaF_spec.1 I.betaF_spec.2.1 _ hm C
    (fun q => by
      unfold θJ
      by_cases h : q.1 <;> simp [h]
      · exact hC q.2
      · linarith [abs_nonneg (F q.2), hC q.2])]
  have : (fun x => I.betaF x * (F (true, x).2 * I.θJ (true, x)) +
      (1 - I.betaF x) * (F (false, x).2 * I.θJ (false, x))) = fun x => F x * I.betaF x := by
    funext x; simp [θJ]; ring
  rw [this]
  unfold sigLaw
  exact integral_map (f := fun x : I.S₁ × I.S₂ => F x * I.betaF x) measurable_snd.aemeasurable
    (hF.mul I.betaF_spec.1).aestronglyMeasurable


lemma indicator_pre {T : Type*} (g' : I.S₁ × I.S₂ → T) (B : Set T) (φ : Bool × I.S₁ × I.S₂ → ℝ)
    (q : Bool × I.S₁ × I.S₂) :
    ((fun q : Bool × I.S₁ × I.S₂ => g' q.2) ⁻¹' B).indicator φ q
      = B.indicator (fun _ => (1:ℝ)) (g' q.2) * φ q := by
  by_cases h : g' q.2 ∈ B
  · rw [Set.indicator_of_mem (show q ∈ (fun q : Bool × I.S₁ × I.S₂ => g' q.2) ⁻¹' B from h),
      Set.indicator_of_mem h, one_mul]
  · rw [Set.indicator_of_notMem (show q ∉ (fun q : Bool × I.S₁ × I.S₂ => g' q.2) ⁻¹' B from h),
      Set.indicator_of_notMem h, zero_mul]

/-- the relabelled instance has the same conditional expectations of the state given any function
of the signals -/
lemma condExp_μJ {T : Type*} [mT : MeasurableSpace T] (g' : I.S₁ × I.S₂ → T) (hg' : Measurable g')
    (r : T → ℝ) (hr : Measurable r) (hrI : ∀ t, r t ∈ Icc (0:ℝ) 1)
    (hfac : condExp (MeasurableSpace.comap (fun p : Bool × I.S₁ × I.S₂ => g' p.2) mT) I.law I.theta
      =ᵐ[I.law] fun p => r (g' p.2)) :
    condExp (MeasurableSpace.comap (fun q : Bool × I.S₁ × I.S₂ => g' q.2) mT) I.μJ I.θJ
      =ᵐ[I.μJ] fun q => r (g' q.2) := by
  have hgm : Measurable (fun q : Bool × I.S₁ × I.S₂ => g' q.2) := hg'.comp measurable_snd
  have hm := hgm.comap_le
  have bnd1 : ∀ x, |r x| ≤ 1 := fun x => by rw [abs_le]; constructor <;> linarith [(hrI x).1, (hrI x).2]
  have hrint : ∀ (μ : Measure (Bool × I.S₁ × I.S₂)) [IsFiniteMeasure μ],
      Integrable (fun q : Bool × I.S₁ × I.S₂ => r (g' q.2)) μ := fun μ _ =>
    Integrable.of_bound (hr.comp hgm).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun q => by rw [Real.norm_eq_abs]; exact bnd1 _)
  have hθint : Integrable I.θJ I.μJ :=
    Integrable.of_bound I.measurable_θJ.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun q => by unfold θJ; split_ifs <;> simp)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hθint
    (fun s _ _ => (hrint _).integrableOn) ?_ ?_).symm
  · intro s hs _
    obtain ⟨B, hB, rfl⟩ := hs
    have hs' : MeasurableSet ((fun q : Bool × I.S₁ × I.S₂ => g' q.2) ⁻¹' B) := hgm hB
    have hFB : Measurable (fun x : I.S₁ × I.S₂ => B.indicator (fun _ => (1:ℝ)) (g' x)) :=
      (measurable_const.indicator hB).comp hg'
    have FBb : ∀ x : I.S₁ × I.S₂, |B.indicator (fun _ => (1:ℝ)) (g' x)| ≤ 1 := fun x => by
      by_cases h : g' x ∈ B <;> simp [h]
    rw [← integral_indicator hs', ← integral_indicator hs']
    simp only [I.indicator_pre g' B]
    rw [I.relabel_int_sig (fun x => B.indicator (fun _ => (1:ℝ)) (g' x) * r (g' x))
        (hFB.mul (hr.comp hg')) 1 (fun x => by
          rw [abs_mul]; have := FBb x; have := bnd1 (g' x)
          nlinarith [abs_nonneg (B.indicator (fun _ => (1:ℝ)) (g' x)), abs_nonneg (r (g' x))]),
      I.relabel_int_high (fun x => B.indicator (fun _ => (1:ℝ)) (g' x)) hFB 1 FBb]
    -- both sides equal `∫_{pre B} θ dI`
    have L : ∫ p, B.indicator (fun _ => (1:ℝ)) (g' p.2) * r (g' p.2) ∂I.law
        = ∫ p in (fun q : Bool × I.S₁ × I.S₂ => g' q.2) ⁻¹' B, I.theta p ∂I.law := by
      rw [← setIntegral_condExp hm I.integrable_theta ⟨B, hB, rfl⟩,
        setIntegral_congr_ae hs' (hfac.mono fun p hp _ => hp), ← integral_indicator hs']
      simp only [I.indicator_pre g' B]
    have R : ∫ p, B.indicator (fun _ => (1:ℝ)) (g' p.2) * I.betaF p.2 ∂I.law
        = ∫ p in (fun q : Bool × I.S₁ × I.S₂ => g' q.2) ⁻¹' B, I.theta p ∂I.law := by
      have hc := setIntegral_condExp (s := (fun q : Bool × I.S₁ × I.S₂ => g' q.2) ⁻¹' B)
        I.sigma₁₂_le I.integrable_theta
        (⟨g' ⁻¹' B, hg' hB, rfl⟩ : MeasurableSet[I.sigma₁₂] ((fun q : Bool × I.S₁ × I.S₂ => g' q.2) ⁻¹' B))
      rw [← hc, setIntegral_congr_ae hs' (I.betaF_spec.2.2.mono fun p hp _ => hp), ← integral_indicator hs']
      simp only [I.indicator_pre g' B]
    rw [L, R]
  · exact (hr.comp (comap_measurable _)).aestronglyMeasurable


lemma bayes_eq_of_hi (m : MeasurableSpace (Bool × I.S₁ × I.S₂))
    (hm : m ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂)))
    (h : condExp I.sigma₁₂ I.law I.highInd =ᵐ[I.law] condExp m I.law I.highInd) :
    I.bayes =ᵐ[I.law] condExp m I.law I.theta := by
  filter_upwards [I.condExp_theta _ I.sigma₁₂_le, I.condExp_theta m hm, h] with p h1 h2 h3
  unfold bayes; rw [h1, h2, h3]

lemma ae_transfer (E : Set (I.S₁ × I.S₂)) (hE : MeasurableSet E) (h : ∀ᵐ p ∂I.law, p.2 ∈ E) :
    ∀ᵐ q ∂I.μJ, q.2 ∈ E := by
  rw [ae_iff] at h ⊢
  have hmap := Mix.map_snd_mix I.sigLaw I.betaF I.betaF_spec.1 I.betaF_spec.2.1
  have e1 : I.μJ {q | ¬ q.2 ∈ E} = (I.μJ.map Prod.snd) Eᶜ := by
    rw [Measure.map_apply measurable_snd hE.compl]; rfl
  have e2 : I.sigLaw Eᶜ = I.law {p | ¬ p.2 ∈ E} := by
    unfold sigLaw; rw [Measure.map_apply measurable_snd hE.compl]; rfl
  rw [e1, hmap, e2, h]

end Instance

/-- Unknown state values never hurt outside conditional independence (arXiv:2604.24517v2, Sections 4.1
and 4.2): for every instance `(Θ, π)` there is an instance with the known state space `{0,1}` and the
same signal spaces such that every measurable aggregation function has the same regret on both; the
construction keeps the signal law and draws the state `1` with probability `f^Bayes(s)`, so it preserves
the experts' reports and the omniscient forecast, and it preserves the Blackwell order. -/
theorem relabel_spec (I : Instance.{u}) :
    I.relabel.θ₁ = 0 ∧ I.relabel.θ₂ = 1 ∧ (I.IsBlackwellOrdered → I.relabel.IsBlackwellOrdered) ∧
      I.relabel.reportLaw₁ = I.reportLaw₁ ∧ I.relabel.reportLaw₂ = I.reportLaw₂ ∧
      ∀ f : ℝ → ℝ → ℝ, IsAggFn f → Measurable (Function.uncurry f) → regret f I.relabel = regret f I := by
  obtain ⟨r₁, hr₁, hr₁I, hf₁⟩ := I.exists_factor (fun p => p.2.1) (measurable_fst.comp measurable_snd)
  obtain ⟨r₂, hr₂, hr₂I, hf₂⟩ := I.exists_factor (fun p => p.2.2) (measurable_snd.comp measurable_snd)
  obtain ⟨hβm, hβI, hβ⟩ := I.betaF_spec
  have J₁ := I.condExp_μJ (fun x => x.1) measurable_fst r₁ hr₁ hr₁I hf₁
  have J₂ := I.condExp_μJ (fun x => x.2) measurable_snd r₂ hr₂ hr₂I hf₂
  have Jb := I.condExp_μJ (fun x => x) measurable_id I.betaF hβm hβI hβ
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro hBO
    rcases hBO with h | h
    · -- expert 2 informed: `f^Bayes = x₂`
      have hb := I.bayes_eq_of_hi _ I.sigma₂_le h
      have hE : ∀ᵐ p ∂I.law, p.2 ∈ {x : I.S₁ × I.S₂ | I.betaF x = r₂ x.2} := by
        filter_upwards [hβ, hf₂, hb] with p h1 h2 h3
        show I.betaF p.2 = r₂ p.2.2
        rw [← h1, ← h2]; exact h3
      have hT := I.ae_transfer _ (measurableSet_eq_fun hβm (hr₂.comp measurable_snd)) hE
      left
      show condExp (MeasurableSpace.comap (fun q : Bool × I.S₁ × I.S₂ => q.2) inferInstance) I.μJ I.θJ
        =ᵐ[I.μJ] condExp (MeasurableSpace.comap (fun q : Bool × I.S₁ × I.S₂ => q.2.2) I.mS₂) I.μJ I.θJ
      filter_upwards [Jb, J₂, hT] with q h1 h2 h3
      rw [h1, h2]; exact h3
    · have hb := I.bayes_eq_of_hi _ I.sigma₁_le h
      have hE : ∀ᵐ p ∂I.law, p.2 ∈ {x : I.S₁ × I.S₂ | I.betaF x = r₁ x.1} := by
        filter_upwards [hβ, hf₁, hb] with p h1 h2 h3
        show I.betaF p.2 = r₁ p.2.1
        rw [← h1, ← h2]; exact h3
      have hT := I.ae_transfer _ (measurableSet_eq_fun hβm (hr₁.comp measurable_fst)) hE
      right
      show condExp (MeasurableSpace.comap (fun q : Bool × I.S₁ × I.S₂ => q.2) inferInstance) I.μJ I.θJ
        =ᵐ[I.μJ] condExp (MeasurableSpace.comap (fun q : Bool × I.S₁ × I.S₂ => q.2.1) I.mS₁) I.μJ I.θJ
      filter_upwards [Jb, J₁, hT] with q h1 h2 h3
      rw [h1, h2]; exact h3
  · show I.μJ.map (condExp (MeasurableSpace.comap (fun q : Bool × I.S₁ × I.S₂ => q.2.1) I.mS₁) I.μJ I.θJ)
        = I.law.map (condExp I.sigma₁ I.law I.theta)
    rw [Measure.map_congr J₁, Measure.map_congr hf₁]
    have h1 : (fun q : Bool × I.S₁ × I.S₂ => r₁ q.2.1) = (fun x : I.S₁ × I.S₂ => r₁ x.1) ∘ Prod.snd := rfl
    have hg : Measurable (fun x : I.S₁ × I.S₂ => r₁ x.1) := hr₁.comp measurable_fst
    rw [h1, ← Measure.map_map hg measurable_snd (μ := I.μJ),
      ← Measure.map_map hg measurable_snd (μ := I.law), Mix.map_snd_mix I.sigLaw I.betaF hβm hβI]
    rfl
  · show I.μJ.map (condExp (MeasurableSpace.comap (fun q : Bool × I.S₁ × I.S₂ => q.2.2) I.mS₂) I.μJ I.θJ)
        = I.law.map (condExp I.sigma₂ I.law I.theta)
    rw [Measure.map_congr J₂, Measure.map_congr hf₂]
    have h1 : (fun q : Bool × I.S₁ × I.S₂ => r₂ q.2.2) = (fun x : I.S₁ × I.S₂ => r₂ x.2) ∘ Prod.snd := rfl
    have hg : Measurable (fun x : I.S₁ × I.S₂ => r₂ x.2) := hr₂.comp measurable_snd
    rw [h1, ← Measure.map_map hg measurable_snd (μ := I.μJ),
      ← Measure.map_map hg measurable_snd (μ := I.law), Mix.map_snd_mix I.sigLaw I.betaF hβm hβI]
    rfl
  · intro f hf hfm
    rw [lemma_2_1 f hf hfm I.relabel, lemma_2_1 f hf hfm I]
    have hFm : Measurable (fun x : I.S₁ × I.S₂ => (f (r₁ x.1) (r₂ x.2) - I.betaF x) ^ 2) := by
      have : Measurable (fun x : I.S₁ × I.S₂ => f (r₁ x.1) (r₂ x.2)) :=
        hfm.comp ((hr₁.comp measurable_fst).prodMk (hr₂.comp measurable_snd))
      fun_prop
    have hFb : ∀ x : I.S₁ × I.S₂, |(f (r₁ x.1) (r₂ x.2) - I.betaF x) ^ 2| ≤ 1 := fun x => by
      have h1 := hf _ (hr₁I x.1) _ (hr₂I x.2)
      have h2 := hβI x
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [h1.1, h1.2, h2.1, h2.2]
    calc ∫ p, (f (I.relabel.report₁ p) (I.relabel.report₂ p) - I.relabel.bayes p) ^ 2 ∂I.relabel.law
        = ∫ q : Bool × I.S₁ × I.S₂, (f (r₁ q.2.1) (r₂ q.2.2) - I.betaF q.2) ^ 2 ∂I.μJ := by
          show ∫ q : Bool × I.S₁ × I.S₂,
              (f (condExp (MeasurableSpace.comap (fun q : Bool × I.S₁ × I.S₂ => q.2.1) I.mS₁) I.μJ I.θJ q)
                (condExp (MeasurableSpace.comap (fun q : Bool × I.S₁ × I.S₂ => q.2.2) I.mS₂) I.μJ I.θJ q)
              - condExp (MeasurableSpace.comap (fun q : Bool × I.S₁ × I.S₂ => q.2) inferInstance)
                  I.μJ I.θJ q) ^ 2 ∂I.μJ = _
          refine integral_congr_ae ?_
          filter_upwards [J₁, J₂, Jb] with q h1 h2 h3
          rw [h1, h2, h3]
      _ = ∫ p, (f (r₁ p.2.1) (r₂ p.2.2) - I.betaF p.2) ^ 2 ∂I.law :=
          I.relabel_int_sig (fun x => (f (r₁ x.1) (r₂ x.2) - I.betaF x) ^ 2) hFm 1 hFb
      _ = ∫ p, (f (I.report₁ p) (I.report₂ p) - I.bayes p) ^ 2 ∂I.law := by
          refine integral_congr_ae ?_
          filter_upwards [hf₁, hf₂, hβ] with p h1 h2 h3
          show _ = (f (condExp I.sigma₁ I.law I.theta p) (condExp I.sigma₂ I.law I.theta p)
            - condExp I.sigma₁₂ I.law I.theta p) ^ 2
          rw [h1, h2, h3]


/-- Unknown state values never hurt outside conditional independence (arXiv:2604.24517v2, Sections 4.1
and 4.2): for every instance `(Θ, π)` there is an instance with the known state space `{0,1}` and the
same signal spaces such that every measurable aggregation function has the same regret on both; the
construction keeps the signal law and draws the state `1` with probability `f^Bayes(s)`, so it preserves
the experts' reports and the omniscient forecast, and it preserves the Blackwell order. -/
theorem exists_known01_same_regret (I : Instance.{u}) :
    ∃ J : Instance.{u}, J.θ₁ = 0 ∧ J.θ₂ = 1 ∧ (I.IsBlackwellOrdered → J.IsBlackwellOrdered) ∧
      ∀ f : ℝ → ℝ → ℝ, IsAggFn f → Measurable (Function.uncurry f) → regret f J = regret f I := by
  obtain ⟨h0, h1, hBO, _, _, hreg⟩ := relabel_spec I
  exact ⟨I.relabel, h0, h1, hBO, hreg⟩

/-- Section 5 (arXiv:2604.24517v2, p. 19 and Proposition 5.4): the relabelled `{0,1}` instance also has
the same marginal forecast distributions as `(Θ, π)`, so it is indistinguishable for a marginal-aware
aggregator, and every measurable aggregation function has the same regret on both. -/
theorem exists_known01_same_marginals (I : Instance.{u}) :
    ∃ J : Instance.{u}, J.θ₁ = 0 ∧ J.θ₂ = 1 ∧ (I.IsBlackwellOrdered → J.IsBlackwellOrdered) ∧
      J.reportLaw₁ = I.reportLaw₁ ∧ J.reportLaw₂ = I.reportLaw₂ ∧
      ∀ f : ℝ → ℝ → ℝ, IsAggFn f → Measurable (Function.uncurry f) → regret f J = regret f I :=
  ⟨I.relabel, relabel_spec I⟩

/-- With known marginal forecast distributions (Section 5), not knowing the state values still does not
hurt for general and for Blackwell-ordered information structures: for every marginal-aware aggregator
`g` whose selected aggregation functions are measurable, its worst-case regret over all instances equals
its worst-case regret over instances with the known state space `{0,1}`, in both classes. -/
theorem RegM_eq_known01 (g : MarginalAgg) (hg : IsMarginalAgg g)
    (hgm : ∀ P₁ P₂ : Measure ℝ, Measurable (Function.uncurry (g P₁ P₂))) :
    RegM.{u} g (fun _ => True) = RegM.{u} g (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) ∧
    RegM.{u} g Instance.IsBlackwellOrdered =
      RegM.{u} g (fun I => I.IsBlackwellOrdered ∧ I.θ₁ = 0 ∧ I.θ₂ = 1) := by
  have key : ∀ I : Instance.{u}, regretM g I.relabel = regretM g I := by
    intro I
    obtain ⟨_, _, _, e1, e2, hreg⟩ := relabel_spec I
    unfold regretM; rw [e1, e2]
    exact hreg _ (hg _ _) (hgm _ _)
  constructor
  · refine le_antisymm (iSup₂_le fun I _ => ?_) (iSup₂_mono' fun I _ => ⟨I, trivial, le_rfl⟩)
    exact le_iSup₂_of_le I.relabel ⟨rfl, rfl⟩ (by rw [key I])
  · refine le_antisymm (iSup₂_le fun I hI => ?_) (iSup₂_mono' fun I hI => ⟨I, hI.1, le_rfl⟩)
    exact le_iSup₂_of_le I.relabel ⟨(relabel_spec I).2.2.1 hI, rfl, rfl⟩ (by rw [key I])

/-- Not knowing the state values does not hurt for Blackwell-ordered and for general information
structures (arXiv:2604.24517v2, Section 1.1, Corollaries 4.1 and 4.2, Table 1): for every measurable
aggregation function `f`, its worst-case regret over all instances equals its worst-case regret over
instances with the known state space `{0,1}`, both for the general class and for the Blackwell-ordered
class. -/
theorem Reg_eq_known01 (f : ℝ → ℝ → ℝ) (hf : IsAggFn f) (hfm : Measurable (Function.uncurry f)) :
    Reg.{u} f (fun _ => True) = Reg.{u} f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) ∧
    Reg.{u} f Instance.IsBlackwellOrdered =
      Reg.{u} f (fun I => I.IsBlackwellOrdered ∧ I.θ₁ = 0 ∧ I.θ₂ = 1) := by
  constructor
  · refine le_antisymm (iSup₂_le fun I _ => ?_) (iSup₂_mono' fun I _ => ⟨I, trivial, le_rfl⟩)
    obtain ⟨J, h0, h1, _, hreg⟩ := exists_known01_same_regret I
    exact le_iSup₂_of_le J ⟨h0, h1⟩ (by rw [hreg f hf hfm])
  · refine le_antisymm (iSup₂_le fun I hI => ?_) (iSup₂_mono' fun I hI => ⟨I, hI.1, le_rfl⟩)
    obtain ⟨J, h0, h1, hBO, hreg⟩ := exists_known01_same_regret I
    exact le_iSup₂_of_le J ⟨hBO hI, h0, h1⟩ (by rw [hreg f hf hfm])

end PriorAgnosticAgg

open PriorAgnosticAgg MeasureTheory in
theorem solution (g : MarginalAgg) (hg : IsMarginalAgg g)
    (hgm : ∀ P₁ P₂ : Measure ℝ, Measurable (Function.uncurry (g P₁ P₂))) :
    RegM.{u} g (fun _ => True) = RegM.{u} g (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) ∧
    RegM.{u} g Instance.IsBlackwellOrdered =
      RegM.{u} g (fun I => I.IsBlackwellOrdered ∧ I.θ₁ = 0 ∧ I.θ₂ = 1) :=
  RegM_eq_known01 g hg hgm
