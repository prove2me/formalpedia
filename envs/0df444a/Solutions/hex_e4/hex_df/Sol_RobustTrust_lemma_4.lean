-- Prove2me | solution 1 for RobustTrust.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T09:23:41.80284+00:00
-- url     : https://prove2.me/submissions/c50aa582-a57a-4a99-9c53-dee5d2bee72a

import Mathlib
import Definitions.hex_89.hex_8d.Def_RobustTrust_Alignment
import Theorems.hex_93.hex_ac.Thm_RobustTrust_finite_worstCase
open MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction

namespace Lemma4
open RobustTrust
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

variable {Ω : Type} [Fintype Ω]

lemma u_integrable (D : DecisionProblem Ω) (hD : D.IsAdmissible) (ω : Ω) (θ : D.Θ)
    (ν : Measure D.A) [IsFiniteMeasure ν] : Integrable (fun a => D.u a ω θ) ν :=
  (hD.2.2.2.1 ω θ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma u_bdd (D : DecisionProblem Ω) (hD : D.IsAdmissible) (ω : Ω) (θ : D.Θ) :
    BddAbove (range fun a => |D.u a ω θ|) :=
  (isCompact_range (continuous_abs.comp (hD.2.2.2.1 ω θ))).bddAbove

lemma abs_u_le (D : DecisionProblem Ω) (hD : D.IsAdmissible) (ω : Ω) (θ : D.Θ) (a : D.A) :
    |D.u a ω θ| ≤ ⨆ a, |D.u a ω θ| := le_ciSup (u_bdd D hD ω θ) a

lemma inner_sm (D : DecisionProblem Ω) (hD : D.IsAdmissible) (ω : Ω) (κ : Kernel D.Θ D.A)
    [IsSFiniteKernel κ] :
    StronglyMeasurable (fun θ => ∫ a, D.u a ω θ ∂(κ θ)) := by
  apply StronglyMeasurable.integral_kernel_prod_right (f := fun θ a => D.u a ω θ)
  apply Measurable.stronglyMeasurable
  exact (hD.2.2.1 ω).comp measurable_swap

lemma inner_bound (D : DecisionProblem Ω) (hD : D.IsAdmissible) (ω : Ω) (ν : Measure D.A)
    [IsProbabilityMeasure ν] (θ : D.Θ) : ‖∫ a, D.u a ω θ ∂ν‖ ≤ ⨆ a, |D.u a ω θ| := by
  have := norm_integral_le_of_norm_le_const (μ := ν) (f := fun a => D.u a ω θ)
    (C := ⨆ a, |D.u a ω θ|) (Filter.Eventually.of_forall fun a => abs_u_le D hD ω θ a)
  simpa using this

lemma inner_integrable (D : DecisionProblem Ω) (hD : D.IsAdmissible) (ω : Ω) (κ : Kernel D.Θ D.A)
    [IsMarkovKernel κ] : Integrable (fun θ => ∫ a, D.u a ω θ ∂(κ θ)) (D.f ω) := by
  refine Integrable.mono' (hD.2.2.2.2 ω) (inner_sm D hD ω κ).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun θ => inner_bound D hD ω (κ θ) θ

/-- mixture of two Markov kernels -/
noncomputable def mixKernel {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (t : ℝ)
    (κ η : Kernel X Y) : Kernel X Y where
  toFun x := ENNReal.ofReal t • κ x + ENNReal.ofReal (1 - t) • η x
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ((Kernel.measurable_coe κ hs).const_mul _).add ((Kernel.measurable_coe η hs).const_mul _)

lemma mixKernel_apply {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (t : ℝ)
    (κ η : Kernel X Y) (x : X) :
    mixKernel t κ η x = ENNReal.ofReal t • κ x + ENNReal.ofReal (1 - t) • η x := rfl

lemma mixKernel_markov {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (κ η : Kernel X Y) [IsMarkovKernel κ] [IsMarkovKernel η] :
    IsMarkovKernel (mixKernel t κ η) := by
  constructor
  intro x
  constructor
  simp only [mixKernel_apply, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add ht0 (by linarith)]
  simp

lemma payoffProfile_mix (D : DecisionProblem Ω) (hD : D.IsAdmissible) (σ₁ σ₂ : PrivStrat D)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    payoffProfile D ⟨mixKernel t σ₁.1 σ₂.1, by
      haveI := σ₁.2; haveI := σ₂.2; exact mixKernel_markov t ht0 ht1 _ _⟩ =
      t • payoffProfile D σ₁ + (1 - t) • payoffProfile D σ₂ := by
  haveI := σ₁.2; haveI := σ₂.2
  funext ω
  simp only [payoffProfile, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : ∀ θ, ∫ a, D.u a ω θ ∂(mixKernel t σ₁.1 σ₂.1 θ) =
      t * ∫ a, D.u a ω θ ∂(σ₁.1 θ) + (1 - t) * ∫ a, D.u a ω θ ∂(σ₂.1 θ) := by
    intro θ
    rw [mixKernel_apply, integral_add_measure, integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal ht0, ENNReal.toReal_ofReal (by linarith)]
    · simp [smul_eq_mul]
    · exact (u_integrable D hD ω θ (σ₁.1 θ)).smul_measure ENNReal.ofReal_ne_top
    · exact (u_integrable D hD ω θ (σ₂.1 θ)).smul_measure ENNReal.ofReal_ne_top
  simp_rw [h1]
  rw [integral_add, integral_const_mul, integral_const_mul]
  · exact (inner_integrable D hD ω σ₁.1).const_mul _
  · exact (inner_integrable D hD ω σ₂.1).const_mul _




lemma cont_coord (ω : Ω) : Continuous (fun a : Belief Ω => a.1 ω) :=
  (continuous_apply ω).comp continuous_subtype_val

lemma meas_coord (ω : Ω) : Measurable (fun a : Belief Ω => a.1 ω) := (cont_coord ω).measurable

lemma coord_mem (a : Belief Ω) (ω : Ω) : a.1 ω ∈ Icc (0:ℝ) 1 :=
  ⟨a.2.1 ω, by
    have h := a.2.2
    rw [← h]
    exact Finset.single_le_sum (fun i _ => a.2.1 i) (Finset.mem_univ ω)⟩

lemma integrable_coord (τ : Measure (Belief Ω)) [IsFiniteMeasure τ] (ω : Ω) (c : ℝ) :
    Integrable (fun s : Belief Ω => s.1 ω - c) τ := by
  refine Integrable.sub ?_ (integrable_const c)
  refine Integrable.of_bound (meas_coord ω).aestronglyMeasurable 1 ?_
  exact Filter.Eventually.of_forall (fun s => by
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [(coord_mem s ω).1, (coord_mem s ω).2])

lemma integrable_coord0 (τ : Measure (Belief Ω)) [IsFiniteMeasure τ] (ω : Ω) :
    Integrable (fun s : Belief Ω => s.1 ω) τ :=
  (integrable_coord τ ω 0).congr (Filter.Eventually.of_forall (fun s => by simp))

/-- Real value of the message law. -/
lemma msgLaw_real (τ : Measure (Belief Ω)) [IsProbabilityMeasure τ] (α : ℝ) (hα : α ∈ Icc (0:ℝ) 1)
    (β : ReportStrat Ω) (A : Set (Belief Ω)) (hA : MeasurableSet A) :
    (msgLaw τ α β A).toReal = α * (τ A).toReal + (1 - α) * ∫ s, (β.1 s A).toReal ∂τ := by
  haveI := β.2
  unfold msgLaw
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.bind_apply hA β.1.aemeasurable, smul_eq_mul, smul_eq_mul]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_)]
  · rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hα.1,
      ENNReal.toReal_ofReal (by linarith [hα.2])]
    congr 2
    rw [integral_toReal]
    · exact (β.1.measurable_coe hA).aemeasurable
    · exact Filter.Eventually.of_forall (fun s => measure_lt_top _ _)
  · refine ne_top_of_le_ne_top (ENNReal.one_ne_top) ?_
    calc ∫⁻ s, β.1 s A ∂τ ≤ ∫⁻ _s, 1 ∂τ := lintegral_mono (fun s => prob_le_one)
      _ = 1 := by simp

/-- Uninformativeness in terms of the centred coordinates. -/
lemma uninf_iff (μ₀ : Belief Ω) (τ : Measure (Belief Ω)) [IsProbabilityMeasure τ] (α : ℝ)
    (hα : α ∈ Icc (0:ℝ) 1) (β : ReportStrat Ω) :
    IsUninformative τ α β μ₀ ↔ ∀ (ω : Ω) (A : Set (Belief Ω)), MeasurableSet A →
      α * ∫ s in A, (s.1 ω - μ₀.1 ω) ∂τ +
        (1 - α) * ∫ s, (s.1 ω - μ₀.1 ω) * (β.1 s A).toReal ∂τ = 0 := by
  haveI := β.2
  have key : ∀ (ω : Ω) (A : Set (Belief Ω)), MeasurableSet A →
      (∫ m in A, (μ₀.1 ω) ∂(msgLaw τ α β) -
        (α * ∫ s in A, s.1 ω ∂τ + (1 - α) * ∫ s, s.1 ω * (β.1 s A).toReal ∂τ)) =
      -(α * ∫ s in A, (s.1 ω - μ₀.1 ω) ∂τ +
        (1 - α) * ∫ s, (s.1 ω - μ₀.1 ω) * (β.1 s A).toReal ∂τ) := by
    intro ω A hA
    rw [setIntegral_const, smul_eq_mul, measureReal_def, msgLaw_real τ α hα β A hA]
    have hb : ∀ s, (β.1 s A).toReal ∈ Icc (0:ℝ) 1 := fun s =>
      ⟨ENNReal.toReal_nonneg, by
        have := prob_le_one (μ := β.1 s) (s := A)
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)⟩
    have i1 : Integrable (fun s : Belief Ω => s.1 ω * (β.1 s A).toReal) τ := by
      refine Integrable.of_bound ((meas_coord ω).mul
        (β.1.measurable_coe hA).ennreal_toReal).aestronglyMeasurable 1 ?_
      exact Filter.Eventually.of_forall (fun s => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (coord_mem s ω).1,
          abs_of_nonneg (hb s).1]
        nlinarith [(coord_mem s ω).1, (coord_mem s ω).2, (hb s).1, (hb s).2])
    have i2 : Integrable (fun s : Belief Ω => (β.1 s A).toReal) τ := by
      refine Integrable.of_bound (β.1.measurable_coe hA).ennreal_toReal.aestronglyMeasurable 1 ?_
      exact Filter.Eventually.of_forall (fun s => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hb s).1]; exact (hb s).2)
    have e1 : ∫ s in A, (s.1 ω - μ₀.1 ω) ∂τ = ∫ s in A, s.1 ω ∂τ - (τ A).toReal * μ₀.1 ω := by
      rw [integral_sub, setIntegral_const, smul_eq_mul, measureReal_def]
      · exact (integrable_coord0 τ ω).integrableOn
      · exact integrable_const _
    have e2 : ∫ s, (s.1 ω - μ₀.1 ω) * (β.1 s A).toReal ∂τ =
        ∫ s, s.1 ω * (β.1 s A).toReal ∂τ - μ₀.1 ω * ∫ s, (β.1 s A).toReal ∂τ := by
      rw [← integral_const_mul, ← integral_sub i1 (i2.const_mul _)]
      congr 1; funext s; ring
    rw [e1, e2]; ring
  constructor
  · intro h ω A hA
    have := key ω A hA
    rw [h.2 ω A hA, sub_self] at this
    linarith
  · intro h
    refine ⟨measurable_const, fun ω A hA => ?_⟩
    have := key ω A hA
    rw [h ω A hA, neg_zero] at this
    linarith

lemma realb_mem (β : ReportStrat Ω) (s : Belief Ω) (A : Set (Belief Ω)) :
    (β.1 s A).toReal ∈ Icc (0:ℝ) 1 := by
  haveI := β.2
  exact ⟨ENNReal.toReal_nonneg, by
    have := prob_le_one (μ := β.1 s) (s := A)
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)⟩

lemma comp_integral (ρ : Measure (Belief Ω)) [IsFiniteMeasure ρ] (β : ReportStrat Ω)
    (φ : Belief Ω → ℝ) (hφ : Measurable φ) (K : ℝ) (hK : ∀ x, |φ x| ≤ K) :
    ∫ m, φ m ∂(ρ.bind β.1) = ∫ s, ∫ m, φ m ∂(β.1 s) ∂ρ := by
  haveI := β.2
  have h1 : ρ.bind β.1 = (ρ ⊗ₘ β.1).snd := (Measure.snd_compProd ρ β.1).symm
  rw [h1, Measure.snd, integral_map measurable_snd.aemeasurable hφ.aestronglyMeasurable,
    Measure.integral_compProd]
  exact Integrable.of_bound (hφ.comp measurable_snd).aestronglyMeasurable K
    (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hK p.2)

lemma fin_smul (c : ℝ) (μ : Measure (Belief Ω)) [IsFiniteMeasure μ] :
    IsFiniteMeasure (ENNReal.ofReal c • μ) :=
  by
    constructor
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

/-- density measure -/
noncomputable def dens (τ : Measure (Belief Ω)) (ω : Ω) : Measure (Belief Ω) :=
  τ.withDensity (fun s => ENNReal.ofReal (s.1 ω))

lemma dens_apply (τ : Measure (Belief Ω)) [IsFiniteMeasure τ] (ω : Ω) (A : Set (Belief Ω))
    (hA : MeasurableSet A) : (dens τ ω A).toReal = ∫ s in A, s.1 ω ∂τ := by
  unfold dens
  rw [withDensity_apply _ hA, integral_eq_lintegral_of_nonneg_ae]
  · exact Filter.Eventually.of_forall (fun s => (coord_mem s ω).1)
  · exact (meas_coord ω).aestronglyMeasurable

instance dens_finite (τ : Measure (Belief Ω)) [IsFiniteMeasure τ] (ω : Ω) :
    IsFiniteMeasure (dens τ ω) := by
  unfold dens
  refine isFiniteMeasure_withDensity_ofReal ?_
  exact (integrable_coord0 τ ω).hasFiniteIntegral

lemma dens_integral (τ : Measure (Belief Ω)) [IsFiniteMeasure τ] (ω : Ω) (φ : Belief Ω → ℝ) :
    ∫ s, φ s ∂(dens τ ω) = ∫ s, s.1 ω * φ s ∂τ := by
  unfold dens
  rw [integral_withDensity_eq_integral_toReal_smul₀ ((meas_coord ω).ennreal_ofReal.aemeasurable)
    (Filter.Eventually.of_forall (fun s => ENNReal.ofReal_lt_top))]
  congr 1; funext s
  rw [ENNReal.toReal_ofReal (coord_mem s ω).1, smul_eq_mul]

lemma bind_dens_apply (τ : Measure (Belief Ω)) [IsFiniteMeasure τ] (ω : Ω) (β : ReportStrat Ω)
    (A : Set (Belief Ω)) (hA : MeasurableSet A) :
    ((dens τ ω).bind β.1 A).toReal = ∫ s, s.1 ω * (β.1 s A).toReal ∂τ := by
  haveI := β.2
  have : ((dens τ ω).bind β.1 A).toReal = ∫ m, A.indicator (fun _ => (1:ℝ)) m ∂((dens τ ω).bind β.1) := by
    rw [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
  rw [this, comp_integral _ β _ (measurable_const.indicator hA) 1 (fun x => by
    by_cases hx : x ∈ A <;> simp [hx]), dens_integral]
  congr 1; funext s
  rw [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]

lemma ext_fun (μ₀ : Belief Ω) (τ : Measure (Belief Ω)) [IsProbabilityMeasure τ] (α : ℝ)
    (hα : α ∈ Icc (0:ℝ) 1) (β : ReportStrat Ω) (hβ : IsUninformative τ α β μ₀) (ω : Ω)
    (φ : Belief Ω → ℝ) (hφ : Measurable φ) (K : ℝ) (hK : ∀ x, |φ x| ≤ K) :
    α * ∫ s, s.1 ω * φ s ∂τ + (1 - α) * ∫ s, s.1 ω * ∫ m, φ m ∂(β.1 s) ∂τ =
      μ₀.1 ω * (α * ∫ s, φ s ∂τ + (1 - α) * ∫ s, ∫ m, φ m ∂(β.1 s) ∂τ) := by
  haveI := β.2
  set ν₁ : Measure (Belief Ω) :=
    ENNReal.ofReal α • dens τ ω + ENNReal.ofReal (1 - α) • (dens τ ω).bind β.1 with hν₁
  set ν₂ : Measure (Belief Ω) := ENNReal.ofReal (μ₀.1 ω) • msgLaw τ α β with hν₂
  have hfin_bind : ∀ (ρ : Measure (Belief Ω)) [IsFiniteMeasure ρ], IsFiniteMeasure (ρ.bind β.1) :=
    fun ρ _ => by
      have : ρ.bind β.1 = (ρ ⊗ₘ β.1).snd := (Measure.snd_compProd ρ β.1).symm
      rw [this]; infer_instance
  haveI := hfin_bind (dens τ ω)
  haveI := hfin_bind τ
  have hq : msgLaw τ α β = ENNReal.ofReal α • τ + ENNReal.ofReal (1 - α) • τ.bind β.1 := rfl
  haveI := fin_smul α τ
  haveI := fin_smul (1 - α) (τ.bind β.1)
  haveI := fin_smul α (dens τ ω)
  haveI := fin_smul (1 - α) ((dens τ ω).bind β.1)
  haveI : IsFiniteMeasure (msgLaw τ α β) := by rw [hq]; infer_instance
  haveI := fin_smul (μ₀.1 ω) (msgLaw τ α β)
  haveI : IsFiniteMeasure ν₁ := by rw [hν₁]; infer_instance
  have heq : ν₁ = ν₂ := by
    ext A hA
    have h1 : ν₁ A ≠ ⊤ := measure_ne_top _ _
    have h2 : ν₂ A ≠ ⊤ := measure_ne_top _ _
    rw [← ENNReal.toReal_eq_toReal_iff' h1 h2]
    have hpost := hβ.2 ω A hA
    rw [setIntegral_const, smul_eq_mul, measureReal_def] at hpost
    rw [hν₁, hν₂, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, Measure.smul_apply,
      smul_eq_mul, smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hα.1,
      ENNReal.toReal_ofReal (by linarith [hα.2]), ENNReal.toReal_ofReal (μ₀.2.1 ω),
      dens_apply τ ω A hA, bind_dens_apply τ ω β A hA]
    linarith
  have hint : ∀ (ρ : Measure (Belief Ω)) [IsFiniteMeasure ρ], Integrable φ ρ := fun ρ _ =>
    Integrable.of_bound hφ.aestronglyMeasurable K
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hK x)
  have hI := congrArg (fun ν => ∫ m, φ m ∂ν) heq
  simp only [hν₁, hν₂] at hI
  rw [integral_add_measure (by exact (hint _).smul_measure ENNReal.ofReal_ne_top)
    (by exact (hint _).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_smul_measure, hq,
    integral_add_measure (by exact (hint _).smul_measure ENNReal.ofReal_ne_top)
    (by exact (hint _).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal hα.1, ENNReal.toReal_ofReal (by linarith [hα.2]),
    ENNReal.toReal_ofReal (μ₀.2.1 ω), dens_integral,
    comp_integral _ β φ hφ K hK, comp_integral _ β φ hφ K hK, dens_integral] at hI
  simpa [smul_eq_mul] using hI

/-! ### The feasible set -/

lemma zero_mem (μ₀ : Belief Ω) (τ : Measure (Belief Ω)) [IsProbabilityMeasure τ]
    (hbar : ∀ ω, ∫ s, s.1 ω ∂τ = μ₀.1 ω) : ∃ β : ReportStrat Ω, IsUninformative τ 0 β μ₀ := by
  refine ⟨(⟨Kernel.const _ τ, inferInstance⟩ : ReportStrat Ω), ?_⟩
  refine (uninf_iff μ₀ τ 0 ⟨le_refl _, zero_le_one⟩ _).2 ?_
  intro ω A hA
  simp only [zero_mul, zero_add, sub_zero, one_mul, Kernel.const_apply]
  rw [integral_mul_const, integral_sub (integrable_coord0 τ ω) (integrable_const _), hbar ω]
  simp

/-- Mixture of two kernels. -/
noncomputable def mixK (t : ℝ) (κ η : Kernel (Belief Ω) (Belief Ω)) :
    Kernel (Belief Ω) (Belief Ω) :=
  ⟨fun x => ENNReal.ofReal t • κ x + ENNReal.ofReal (1 - t) • η x, by
    refine Measure.measurable_of_measurable_coe _ (fun A hA => ?_)
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    exact ((κ.measurable_coe hA).const_mul _).add ((η.measurable_coe hA).const_mul _)⟩

lemma mixK_apply (t : ℝ) (κ η : Kernel (Belief Ω) (Belief Ω)) (x : Belief Ω) :
    mixK t κ η x = ENNReal.ofReal t • κ x + ENNReal.ofReal (1 - t) • η x := rfl

lemma mixK_markov (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (κ η : Kernel (Belief Ω) (Belief Ω))
    [IsMarkovKernel κ] [IsMarkovKernel η] : IsMarkovKernel (mixK t κ η) := by
  constructor; intro x; constructor
  rw [mixK_apply, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, measure_univ,
    measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add ht.1
    (by linarith [ht.2])]
  simp

lemma mixK_real (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (κ η : Kernel (Belief Ω) (Belief Ω))
    [IsMarkovKernel κ] [IsMarkovKernel η] (x : Belief Ω) (A : Set (Belief Ω)) :
    (mixK t κ η x A).toReal = t * (κ x A).toReal + (1 - t) * (η x A).toReal := by
  rw [mixK_apply, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul,
    smul_eq_mul, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ht.1,
    ENNReal.toReal_ofReal (by linarith [ht.2])]

lemma down_closed (μ₀ : Belief Ω) (τ : Measure (Belief Ω)) [IsProbabilityMeasure τ]
    (α α' : ℝ) (h0 : 0 ≤ α) (hle : α ≤ α') (h1 : α' ≤ 1) (β' : ReportStrat Ω)
    (hβ' : IsUninformative τ α' β' μ₀) : ∃ β : ReportStrat Ω, IsUninformative τ α β μ₀ := by
  haveI := β'.2
  rcases eq_or_lt_of_le (le_trans hle h1) with h | h
  · subst h
    obtain rfl : α' = 1 := le_antisymm h1 hle
    exact ⟨β', hβ'⟩
  set t := (α' - α) / (1 - α) with ht
  have h1a : 0 < 1 - α := by linarith
  have htI : t ∈ Icc (0:ℝ) 1 := ⟨div_nonneg (by linarith) h1a.le,
    (div_le_one h1a).2 (by linarith)⟩
  let κ : Kernel (Belief Ω) (Belief Ω) := Kernel.deterministic id measurable_id
  haveI : IsMarkovKernel (mixK t κ β'.1) := mixK_markov t htI κ β'.1
  refine ⟨(⟨mixK t κ β'.1, inferInstance⟩ : ReportStrat Ω), ?_⟩
  have hα'I : α' ∈ Icc (0:ℝ) 1 := ⟨le_trans h0 hle, h1⟩
  rw [uninf_iff μ₀ τ α' hα'I] at hβ'
  refine (uninf_iff μ₀ τ α ⟨h0, le_trans hle h1⟩ _).2 ?_
  intro ω A hA
  have e := hβ' ω A hA
  simp only
  have hdet : ∀ s, (κ s A).toReal = A.indicator (fun _ => (1:ℝ)) s := by
    intro s
    simp only [κ, Kernel.deterministic_apply, id]
    by_cases hs : s ∈ A <;> simp [hs, Measure.dirac_apply' _ hA]
  have hint1 : Integrable (fun s : Belief Ω => (s.1 ω - μ₀.1 ω) * (β'.1 s A).toReal) τ := by
    refine (integrable_coord τ ω _).mul_of_top_left ?_
    refine memLp_top_of_bound (β'.1.measurable_coe hA).ennreal_toReal.aestronglyMeasurable 1
      (Filter.Eventually.of_forall (fun s => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (realb_mem β' s A).1]; exact (realb_mem β' s A).2
  have hint2 : Integrable (fun s : Belief Ω => A.indicator (fun s => s.1 ω - μ₀.1 ω) s) τ :=
    (integrable_coord τ ω _).indicator hA
  have hmix : ∫ s, (s.1 ω - μ₀.1 ω) * (mixK t κ β'.1 s A).toReal ∂τ =
      t * ∫ s in A, (s.1 ω - μ₀.1 ω) ∂τ +
        (1 - t) * ∫ s, (s.1 ω - μ₀.1 ω) * (β'.1 s A).toReal ∂τ := by
    simp_rw [mixK_real t htI κ β'.1, hdet]
    rw [← integral_indicator hA, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hint2.const_mul _) (hint1.const_mul _)]
    congr 1; funext s
    by_cases hs : s ∈ A <;> simp [hs] <;> ring
  rw [hmix]
  have : α * ∫ s in A, (s.1 ω - μ₀.1 ω) ∂τ + (1 - α) * (t * ∫ s in A, (s.1 ω - μ₀.1 ω) ∂τ +
      (1 - t) * ∫ s, (s.1 ω - μ₀.1 ω) * (β'.1 s A).toReal ∂τ) =
      α' * ∫ s in A, (s.1 ω - μ₀.1 ω) ∂τ +
        (1 - α') * ∫ s, (s.1 ω - μ₀.1 ω) * (β'.1 s A).toReal ∂τ := by
    rw [ht]; field_simp; ring
  rw [this, e]

/-! ### Payoffs -/

lemma bdd_int (ρ : Measure (Belief Ω)) [IsFiniteMeasure ρ] (f : Belief Ω → ℝ) (hf : Measurable f)
    (K : ℝ) (hK : ∀ x, |f x| ≤ K) : Integrable f ρ :=
  Integrable.of_bound hf.aestronglyMeasurable K
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hK x)

noncomputable def Cw (D : DecisionProblem Ω) (ω : Ω) : ℝ := ∫ θ, ⨆ a, |D.u a ω θ| ∂(D.f ω)
noncomputable def Ctot (D : DecisionProblem Ω) : ℝ := ∑ ω, Cw D ω

section payoff
variable (D : DecisionProblem Ω) (hD : D.IsAdmissible)
include hD

lemma g_meas (σ : AgentStrat D) : Measurable (stratProfile D σ) := (finite_worstCase D hD).1 σ

lemma g_bound (σ : AgentStrat D) (m : Belief Ω) (ω : Ω) : |stratProfile D σ m ω| ≤ Cw D ω :=
  (finite_worstCase D hD).2.1 σ m ω

lemma g_coord_meas (σ : AgentStrat D) (ω : Ω) : Measurable (fun m => stratProfile D σ m ω) :=
  (measurable_pi_apply ω).comp (g_meas D hD σ)

lemma dot_bound (p : Belief Ω) (σ : AgentStrat D) (m : Belief Ω) :
    |dot p.1 (stratProfile D σ m)| ≤ Ctot D := by
  unfold dot Ctot
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ω _ => ?_)
  rw [abs_mul, abs_of_nonneg (coord_mem p ω).1]
  have := g_bound D hD σ m ω
  have h0 : 0 ≤ |stratProfile D σ m ω| := abs_nonneg _
  nlinarith [(coord_mem p ω).2]

omit hD in
lemma inner_meas (β : ReportStrat Ω) (F : Belief Ω × Belief Ω → ℝ) (hF : Measurable F) :
    Measurable (fun s => ∫ m, F (s, m) ∂(β.1 s)) := by
  haveI := β.2
  exact (StronglyMeasurable.integral_kernel_prod_right' (κ := β.1) hF.stronglyMeasurable).measurable

lemma payoffV_eq (μ₀ : Belief Ω) (τ : Measure (Belief Ω)) [IsProbabilityMeasure τ] (α : ℝ)
    (hα : α ∈ Icc (0:ℝ) 1) (β : ReportStrat Ω) (hβ : IsUninformative τ α β μ₀)
    (σ : AgentStrat D) :
    payoffV D τ α β σ = α * ∫ s, dot μ₀.1 (stratProfile D σ s) ∂τ +
      (1 - α) * ∫ s, ∫ m, dot μ₀.1 (stratProfile D σ m) ∂(β.1 s) ∂τ := by
  haveI := β.2
  set g := stratProfile D σ with hg
  have hgm := g_coord_meas D hD σ
  have hgb := g_bound D hD σ
  -- inner integrals
  have hin : ∀ (p : Ω → ℝ) (s : Belief Ω),
      ∫ m, dot p (g m) ∂(β.1 s) = ∑ ω, p ω * ∫ m, g m ω ∂(β.1 s) := by
    intro p s
    unfold dot
    rw [integral_finsetSum _ (fun ω _ => (bdd_int _ _ (hgm ω) _ (hgb · ω)).const_mul _)]
    simp_rw [integral_const_mul]
    rfl
  have hI : ∀ ω, Measurable (fun s => ∫ m, g m ω ∂(β.1 s)) := fun ω =>
    inner_meas β (fun p => g p.2 ω) ((hgm ω).comp measurable_snd)
  have hIb : ∀ ω s, |∫ m, g m ω ∂(β.1 s)| ≤ Cw D ω := by
    intro ω s
    have := norm_integral_le_of_norm_le_const (μ := β.1 s) (f := fun m => g m ω)
      (C := Cw D ω) (Filter.Eventually.of_forall fun m => by
        rw [Real.norm_eq_abs]; exact hgb m ω)
    simpa [Real.norm_eq_abs] using this
  have hK : ∀ ω, 0 ≤ Cw D ω := fun ω => le_trans (abs_nonneg _) (hgb μ₀ ω)
  have houter : ∀ (p : Belief Ω → Ω → ℝ), (∀ ω, Measurable (fun s => p s ω)) →
      (∀ s ω, |p s ω| ≤ 1) →
      ∫ s, ∑ ω, p s ω * ∫ m, g m ω ∂(β.1 s) ∂τ = ∑ ω, ∫ s, p s ω * ∫ m, g m ω ∂(β.1 s) ∂τ := by
    intro p hp hpb
    rw [integral_finsetSum]
    intro ω _
    refine bdd_int τ _ ((hp ω).mul (hI ω)) (Cw D ω)
      (fun s => ?_)
    rw [abs_mul]
    have := hpb s ω; have := hIb ω s; have := abs_nonneg (∫ m, g m ω ∂(β.1 s))
    nlinarith
  have hfirst : ∀ (p : Belief Ω → Ω → ℝ), (∀ ω, Measurable (fun s => p s ω)) →
      (∀ s ω, |p s ω| ≤ 1) →
      ∫ s, dot (p s) (g s) ∂τ = ∑ ω, ∫ s, p s ω * g s ω ∂τ := by
    intro p hp hpb
    unfold dot
    rw [integral_finsetSum]
    intro ω _
    refine bdd_int τ _ ((hp ω).mul (hgm ω)) (Cw D ω)
      (fun s => ?_)
    rw [abs_mul]
    have := hpb s ω; have := hgb s ω; have := abs_nonneg (g s ω)
    nlinarith
  have hpb1 : ∀ (s : Belief Ω) ω, |s.1 ω| ≤ 1 := fun s ω => by
    rw [abs_of_nonneg (coord_mem s ω).1]; exact (coord_mem s ω).2
  have hpb2 : ∀ (_s : Belief Ω) ω, |μ₀.1 ω| ≤ 1 := fun _ ω => hpb1 μ₀ ω
  have hm1 : ∀ ω, Measurable (fun s : Belief Ω => s.1 ω) := meas_coord
  have hm2 : ∀ ω, Measurable (fun _s : Belief Ω => μ₀.1 ω) := fun _ => measurable_const
  unfold payoffV
  have hx : ∫ s, ∫ m, dot s.1 (stratProfile D σ m) ∂(β.1 s) ∂τ =
      ∫ s, ∑ ω, s.1 ω * ∫ m, g m ω ∂(β.1 s) ∂τ :=
    integral_congr_ae (Filter.Eventually.of_forall fun s => hin s.1 s)
  rw [hx]
  simp_rw [hin]
  rw [hfirst (fun s => s.1) hm1 hpb1, hfirst (fun _ => μ₀.1) hm2 hpb2,
    houter (fun s => s.1) hm1 hpb1, houter (fun _ => μ₀.1) hm2 hpb2]
  simp_rw [integral_const_mul]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  have e := ext_fun μ₀ τ α hα β hβ ω (fun m => g m ω) (hgm ω) (Cw D ω) (hgb · ω)
  linarith

lemma bdd_priv (μ₀ : Belief Ω) :
    BddAbove (Set.range fun σ' : PrivStrat D => privPayoff D σ' μ₀) := by
  refine ⟨Ctot D, ?_⟩
  rintro _ ⟨σ', rfl⟩
  let σc : AgentStrat D := ⟨σ'.1.comap Prod.snd measurable_snd, by
    haveI := σ'.2; exact Kernel.IsMarkovKernel.comap _ _⟩
  have : privPayoff D σ' μ₀ = dot μ₀.1 (stratProfile D σc μ₀) := rfl
  show privPayoff D σ' μ₀ ≤ _
  rw [this]
  exact le_trans (le_abs_self _) (dot_bound D hD μ₀ σc μ₀)

lemma payoffV_le (μ₀ : Belief Ω) (τ : Measure (Belief Ω)) [IsProbabilityMeasure τ] (α : ℝ)
    (hα : α ∈ Icc (0:ℝ) 1) (β : ReportStrat Ω) (hβ : IsUninformative τ α β μ₀)
    (σ : AgentStrat D) : payoffV D τ α β σ ≤ indirectU D μ₀ := by
  haveI := β.2
  rw [payoffV_eq D hD μ₀ τ α hα β hβ σ]
  have hle : ∀ m, dot μ₀.1 (stratProfile D σ m) ≤ indirectU D μ₀ := fun m =>
    le_ciSup (bdd_priv D hD μ₀) (privAt D σ m)
  have hm : Measurable (fun m => dot μ₀.1 (stratProfile D σ m)) := by
    unfold dot
    exact Finset.measurable_sum _ (fun ω _ => measurable_const.mul (g_coord_meas D hD σ ω))
  have hb : ∀ m, |dot μ₀.1 (stratProfile D σ m)| ≤ Ctot D := dot_bound D hD μ₀ σ
  have h1 : ∫ s, dot μ₀.1 (stratProfile D σ s) ∂τ ≤ indirectU D μ₀ := by
    calc _ ≤ ∫ _s, indirectU D μ₀ ∂τ := integral_mono (bdd_int τ _ hm _ hb) (integrable_const _) hle
      _ = indirectU D μ₀ := by simp
  have h2 : ∫ s, ∫ m, dot μ₀.1 (stratProfile D σ m) ∂(β.1 s) ∂τ ≤ indirectU D μ₀ := by
    have hin : ∀ s, ∫ m, dot μ₀.1 (stratProfile D σ m) ∂(β.1 s) ≤ indirectU D μ₀ := by
      intro s
      calc _ ≤ ∫ _m, indirectU D μ₀ ∂(β.1 s) :=
            integral_mono (bdd_int _ _ hm _ hb) (integrable_const _) hle
        _ = indirectU D μ₀ := by simp
    have hinm := inner_meas β (fun p => dot μ₀.1 (stratProfile D σ p.2)) (hm.comp measurable_snd)
    have hinb : ∀ s, |∫ m, dot μ₀.1 (stratProfile D σ m) ∂(β.1 s)| ≤ Ctot D := by
      intro s
      have := norm_integral_le_of_norm_le_const (μ := β.1 s)
        (f := fun m => dot μ₀.1 (stratProfile D σ m)) (C := Ctot D)
        (Filter.Eventually.of_forall fun m => by rw [Real.norm_eq_abs]; exact hb m)
      simpa [Real.norm_eq_abs] using this
    calc _ ≤ ∫ _s, indirectU D μ₀ ∂τ := integral_mono (bdd_int τ _ hinm _ hinb) (integrable_const _) hin
      _ = indirectU D μ₀ := by simp
  nlinarith [hα.1, hα.2]

lemma XY_bound (τ : Measure (Belief Ω)) [IsProbabilityMeasure τ] (β : ReportStrat Ω)
    (σ : AgentStrat D) :
    |∫ s, dot s.1 (stratProfile D σ s) ∂τ| ≤ Ctot D ∧
      |∫ s, ∫ m, dot s.1 (stratProfile D σ m) ∂(β.1 s) ∂τ| ≤ Ctot D := by
  haveI := β.2
  constructor
  · have := norm_integral_le_of_norm_le_const (μ := τ)
      (f := fun s => dot s.1 (stratProfile D σ s)) (C := Ctot D)
      (Filter.Eventually.of_forall fun s => by rw [Real.norm_eq_abs]; exact dot_bound D hD s σ s)
    simpa [Real.norm_eq_abs] using this
  · have hin : ∀ s, ‖∫ m, dot s.1 (stratProfile D σ m) ∂(β.1 s)‖ ≤ Ctot D := by
      intro s
      have := norm_integral_le_of_norm_le_const (μ := β.1 s)
        (f := fun m => dot s.1 (stratProfile D σ m)) (C := Ctot D)
        (Filter.Eventually.of_forall fun m => by rw [Real.norm_eq_abs]; exact dot_bound D hD s σ m)
      simpa using this
    have := norm_integral_le_of_norm_le_const (μ := τ)
      (f := fun s => ∫ m, dot s.1 (stratProfile D σ m) ∂(β.1 s)) (C := Ctot D)
      (Filter.Eventually.of_forall hin)
    simpa [Real.norm_eq_abs] using this

lemma payoffV_lip (τ : Measure (Belief Ω)) [IsProbabilityMeasure τ] (α α' : ℝ)
    (β : ReportStrat Ω) (σ : AgentStrat D) :
    payoffV D τ α β σ ≤ payoffV D τ α' β σ + 2 * Ctot D * |α - α'| := by
  obtain ⟨h1, h2⟩ := XY_bound D hD τ β σ
  unfold payoffV
  set X := ∫ s, dot s.1 (stratProfile D σ s) ∂τ
  set Y := ∫ s, ∫ m, dot s.1 (stratProfile D σ m) ∂(β.1 s) ∂τ
  have : α * X + (1 - α) * Y - (α' * X + (1 - α') * Y) = (α - α') * (X - Y) := by ring
  have h3 : (α - α') * (X - Y) ≤ |α - α'| * (2 * Ctot D) := by
    calc (α - α') * (X - Y) ≤ |(α - α') * (X - Y)| := le_abs_self _
      _ = |α - α'| * |X - Y| := abs_mul _ _
      _ ≤ |α - α'| * (2 * Ctot D) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        calc |X - Y| ≤ |X| + |Y| := abs_sub _ _
          _ ≤ 2 * Ctot D := by linarith
  linarith

lemma payoffV_lower (τ : Measure (Belief Ω)) [IsProbabilityMeasure τ] (α : ℝ)
    (hα : α ∈ Icc (0:ℝ) 1) (β : ReportStrat Ω) (σ : AgentStrat D) :
    -Ctot D ≤ payoffV D τ α β σ := by
  obtain ⟨h1, h2⟩ := XY_bound D hD τ β σ
  unfold payoffV
  rw [abs_le] at h1 h2
  nlinarith [hα.1, hα.2, h1.1, h2.1]

end payoff


/-! ## Couplings -/

instance instCompactBelief : CompactSpace (Belief Ω) :=
  isCompact_iff_compactSpace.mp (isCompact_stdSimplex ℝ Ω)

/-- Payoff of the profile map `g` against a joint law `χ` of (true belief, message). -/
noncomputable def Vc (τ : Measure (Belief Ω)) (α : ℝ) (χ : Measure (Belief Ω × Belief Ω))
    (g : Belief Ω → Ω → ℝ) : ℝ :=
  α * ∫ s, dot s.1 (g s) ∂τ + (1 - α) * ∫ p, dot p.1.1 (g p.2) ∂χ

lemma meas_dot_pair (g : Belief Ω → Ω → ℝ) (hg : ∀ ω, Measurable fun m => g m ω) :
    Measurable (fun p : Belief Ω × Belief Ω => dot p.1.1 (g p.2)) := by
  unfold dot
  exact Finset.measurable_sum _ (fun ω _ => ((meas_coord ω).comp measurable_fst).mul
    ((hg ω).comp measurable_snd))

lemma payoffV_eq_Vc (D : DecisionProblem Ω) (hD : D.IsAdmissible) (τ : Measure (Belief Ω))
    [IsProbabilityMeasure τ] (α : ℝ) (β : ReportStrat Ω) (σ : AgentStrat D) :
    payoffV D τ α β σ = Vc τ α (τ ⊗ₘ β.1) (stratProfile D σ) := by
  haveI := β.2
  unfold payoffV Vc
  rw [Measure.integral_compProd]
  refine Integrable.of_bound (meas_dot_pair _ (g_coord_meas D hD σ)).aestronglyMeasurable
    (Ctot D) (Filter.Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs]; exact dot_bound D hD p.1 σ p.2

lemma cont_dot_pair (g : Belief Ω → Ω → ℝ) (hg : Continuous g) :
    Continuous (fun p : Belief Ω × Belief Ω => dot p.1.1 (g p.2)) := by
  unfold dot
  exact continuous_finsetSum _ (fun ω _ => ((cont_coord ω).comp continuous_fst).mul
    (((continuous_apply ω).comp hg).comp continuous_snd))

lemma Vc_cont (τ : Measure (Belief Ω)) (α : ℝ) (g : Belief Ω → Ω → ℝ) (hg : Continuous g) :
    Continuous (fun χ : ProbabilityMeasure (Belief Ω × Belief Ω) => Vc τ α (χ : Measure (Belief Ω × Belief Ω)) g) := by
  unfold Vc
  refine continuous_const.add (continuous_const.mul ?_)
  have := ProbabilityMeasure.continuous_integral_boundedContinuousFunction
    (BoundedContinuousFunction.mkOfCompact ⟨_, cont_dot_pair g hg⟩)
  simpa using this

/-- couplings with first marginal `τ` -/
def Γset (τ : Measure (Belief Ω)) : Set (ProbabilityMeasure (Belief Ω × Belief Ω)) :=
  {χ | (χ : Measure (Belief Ω × Belief Ω)).fst = τ}

lemma Γ_compact (τ : Measure (Belief Ω)) [hτ : IsProbabilityMeasure τ] : IsCompact (Γset τ) := by
  apply IsClosed.isCompact
  have : Γset τ = (fun χ : ProbabilityMeasure (Belief Ω × Belief Ω) =>
      χ.map continuous_fst.measurable.aemeasurable) ⁻¹' {(⟨τ, hτ⟩ : ProbabilityMeasure _)} := by
    ext χ
    simp only [Γset, mem_ofPred_eq, mem_preimage, mem_singleton_iff]
    constructor
    · intro h; apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map]; exact h
    · intro h
      have := congrArg (fun ν : ProbabilityMeasure (Belief Ω) => (ν : Measure (Belief Ω))) h
      simp only [ProbabilityMeasure.toMeasure_map] at this
      exact this
  rw [this]
  exact isClosed_singleton.preimage (ProbabilityMeasure.continuous_map continuous_fst)

lemma Vc_mix (τ : Measure (Belief Ω)) [IsProbabilityMeasure τ] (α : ℝ)
    (χ₁ χ₂ : ProbabilityMeasure (Belief Ω × Belief Ω)) (h₁ : χ₁ ∈ Γset τ) (h₂ : χ₂ ∈ Γset τ)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ∃ χ ∈ Γset τ, ∀ g : Belief Ω → Ω → ℝ, Continuous g →
      Vc τ α (χ : Measure (Belief Ω × Belief Ω)) g = a * Vc τ α (χ₁ : Measure _) g + b * Vc τ α (χ₂ : Measure _) g := by
  set ν : Measure (Belief Ω × Belief Ω) :=
    ENNReal.ofReal a • (χ₁ : Measure _) + ENNReal.ofReal b • (χ₂ : Measure _) with hν
  have hνp : IsProbabilityMeasure ν := by
    constructor
    rw [hν, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, measure_univ, measure_univ,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add ha hb, hab]
    simp
  refine ⟨⟨ν, hνp⟩, ?_, ?_⟩
  · show ν.fst = τ
    have fs : ∀ (c : ENNReal) (μ : Measure (Belief Ω × Belief Ω)), (c • μ).fst = c • μ.fst := by
      intro c μ; simp [Measure.fst, Measure.map_smul]
    rw [hν, Measure.fst_add, fs, fs]
    have e1 : (χ₁ : Measure (Belief Ω × Belief Ω)).fst = τ := h₁
    have e2 : (χ₂ : Measure (Belief Ω × Belief Ω)).fst = τ := h₂
    rw [e1, e2, ← add_smul, ← ENNReal.ofReal_add ha hb, hab]
    simp
  · intro g hg
    show Vc τ α ν g = _
    unfold Vc
    have hi : ∀ (χ : ProbabilityMeasure (Belief Ω × Belief Ω)),
        Integrable (fun p : Belief Ω × Belief Ω => dot p.1.1 (g p.2)) (χ : Measure (Belief Ω × Belief Ω)) := fun χ =>
      (cont_dot_pair g hg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [hν, integral_add_measure ((hi χ₁).smul_measure ENNReal.ofReal_ne_top)
      ((hi χ₂).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb, smul_eq_mul, smul_eq_mul]
    have : b = 1 - a := by linarith
    subst this
    ring

lemma fin_bind (ρ : Measure (Belief Ω)) [IsFiniteMeasure ρ] (β : ReportStrat Ω) :
    IsFiniteMeasure (ρ.bind β.1) := by
  haveI := β.2
  have : ρ.bind β.1 = (ρ ⊗ₘ β.1).snd := (Measure.snd_compProd ρ β.1).symm
  rw [this]; infer_instance

lemma post_of_nu (μ₀ : Belief Ω) (τ : Measure (Belief Ω)) [IsProbabilityMeasure τ] (α : ℝ)
    (hα : α ∈ Icc (0:ℝ) 1) (β : ReportStrat Ω) (ω : Ω)
    (heq : ENNReal.ofReal α • dens τ ω + ENNReal.ofReal (1 - α) • (dens τ ω).bind β.1 =
      ENNReal.ofReal (μ₀.1 ω) • msgLaw τ α β) (A : Set (Belief Ω)) (hA : MeasurableSet A) :
    ∫ m in A, μ₀.1 ω ∂(msgLaw τ α β) =
      α * ∫ s in A, s.1 ω ∂τ + (1 - α) * ∫ s, s.1 ω * (β.1 s A).toReal ∂τ := by
  haveI := β.2
  haveI := fin_bind (dens τ ω) β
  haveI := fin_bind τ β
  have hq : msgLaw τ α β = ENNReal.ofReal α • τ + ENNReal.ofReal (1 - α) • τ.bind β.1 := rfl
  have h : ((ENNReal.ofReal α • dens τ ω + ENNReal.ofReal (1 - α) • (dens τ ω).bind β.1) A).toReal
      = ((ENNReal.ofReal (μ₀.1 ω) • msgLaw τ α β) A).toReal := by rw [heq]
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, Measure.smul_apply,
    smul_eq_mul, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hα.1,
    ENNReal.toReal_ofReal (by linarith [hα.2]), ENNReal.toReal_ofReal (μ₀.2.1 ω),
    dens_apply τ ω A hA, bind_dens_apply τ ω β A hA] at h
  rw [setIntegral_const, smul_eq_mul, measureReal_def]
  linarith

lemma uninf_of_all (μ₀ : Belief Ω) (τ : Measure (Belief Ω)) [IsProbabilityMeasure τ] (α : ℝ)
    (hα : α ∈ Icc (0:ℝ) 1) (χ : ProbabilityMeasure (Belief Ω × Belief Ω)) (hχ : χ ∈ Γset τ)
    (h : ∀ (ω : Ω) (f : Belief Ω →ᵇ ℝ),
      α * ∫ s, s.1 ω * f s ∂τ + (1 - α) * ∫ p, p.1.1 ω * f p.2 ∂(χ : Measure (Belief Ω × Belief Ω)) =
        μ₀.1 ω * (α * ∫ s, f s ∂τ + (1 - α) * ∫ p, f p.2 ∂(χ : Measure (Belief Ω × Belief Ω)))) :
    ∃ β : ReportStrat Ω, IsUninformative τ α β μ₀ := by
  haveI : Nonempty (Belief Ω) := ⟨μ₀⟩
  let β : ReportStrat Ω := ⟨(χ : Measure (Belief Ω × Belief Ω)).condKernel, inferInstance⟩
  haveI := β.2
  have hfst : (χ : Measure (Belief Ω × Belief Ω)).fst = τ := hχ
  have hd : τ ⊗ₘ β.1 = (χ : Measure (Belief Ω × Belief Ω)) := by
    have := Measure.disintegrate (χ : Measure (Belief Ω × Belief Ω))
      (χ : Measure (Belief Ω × Belief Ω)).condKernel
    rwa [hfst] at this
  refine ⟨β, measurable_const, fun ω A hA => post_of_nu μ₀ τ α hα β ω ?_ A hA⟩
  haveI := fin_bind (dens τ ω) β
  haveI := fin_bind τ β
  have hq : msgLaw τ α β = ENNReal.ofReal α • τ + ENNReal.ofReal (1 - α) • τ.bind β.1 := rfl
  haveI := fin_smul α τ
  haveI := fin_smul (1 - α) (τ.bind β.1)
  haveI := fin_smul α (dens τ ω)
  haveI := fin_smul (1 - α) ((dens τ ω).bind β.1)
  haveI : IsFiniteMeasure (msgLaw τ α β) := by rw [hq]; infer_instance
  haveI := fin_smul (μ₀.1 ω) (msgLaw τ α β)
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have hfm : Measurable (fun x => f x) := f.continuous.measurable
  have hfb : ∀ x, |f x| ≤ ‖f‖ := fun x => by
    rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm x
  have hint : ∀ (ρ : Measure (Belief Ω)) [IsFiniteMeasure ρ], Integrable (fun x => f x) ρ :=
    fun ρ _ => bdd_int ρ _ hfm _ hfb
  have hpair1 : ∫ s, s.1 ω * ∫ m, f m ∂(β.1 s) ∂τ = ∫ p, p.1.1 ω * f p.2 ∂(χ : Measure (Belief Ω × Belief Ω)) := by
    rw [← hd, Measure.integral_compProd]
    · congr 1; funext s; exact (integral_const_mul _ _).symm
    · exact Integrable.of_bound (((meas_coord ω).comp measurable_fst).mul
        (hfm.comp measurable_snd)).aestronglyMeasurable ‖f‖
        (Filter.Eventually.of_forall fun p => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (coord_mem p.1 ω).1]
          have := hfb p.2; have := (coord_mem p.1 ω).2; have := abs_nonneg (f p.2)
          nlinarith)
  have hpair2 : ∫ s, ∫ m, f m ∂(β.1 s) ∂τ = ∫ p, f p.2 ∂(χ : Measure (Belief Ω × Belief Ω)) := by
    rw [← hd, Measure.integral_compProd]
    exact Integrable.of_bound (hfm.comp measurable_snd).aestronglyMeasurable ‖f‖
        (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hfb p.2)
  rw [integral_add_measure ((hint _).smul_measure ENNReal.ofReal_ne_top)
      ((hint _).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_smul_measure, hq,
    integral_add_measure ((hint _).smul_measure ENNReal.ofReal_ne_top)
      ((hint _).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal hα.1, ENNReal.toReal_ofReal (by linarith [hα.2]),
    ENNReal.toReal_ofReal (μ₀.2.1 ω), dens_integral,
    comp_integral _ β _ hfm _ hfb, comp_integral _ β _ hfm _ hfb, dens_integral, hpair1, hpair2]
  simpa [smul_eq_mul] using h ω f

/-! ## The linear functional `L` -/

noncomputable def L (τ : Measure (Belief Ω)) (α : ℝ) (χ : Measure (Belief Ω × Belief Ω))
    (F : Belief Ω × Belief Ω → ℝ) : ℝ :=
  α * ∫ s, F (s, s) ∂τ + (1 - α) * ∫ p, F p ∂χ

section Lin
variable (τ : Measure (Belief Ω)) [IsProbabilityMeasure τ] (α : ℝ)
  (χ : ProbabilityMeasure (Belief Ω × Belief Ω))

lemma int_diag (F : Belief Ω × Belief Ω → ℝ) (hF : Continuous F) :
    Integrable (fun s : Belief Ω => F (s, s)) τ :=
  (hF.comp (continuous_id.prodMk continuous_id)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma int_pair (F : Belief Ω × Belief Ω → ℝ) (hF : Continuous F) :
    Integrable F (χ : Measure (Belief Ω × Belief Ω)) :=
  hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma L_add (F G : Belief Ω × Belief Ω → ℝ) (hF : Continuous F) (hG : Continuous G) :
    L τ α χ (fun p => F p + G p) = L τ α χ F + L τ α χ G := by
  unfold L
  rw [integral_add (int_diag τ F hF) (int_diag τ G hG),
    integral_add (int_pair χ F hF) (int_pair χ G hG)]
  ring

lemma L_smul (c : ℝ) (F : Belief Ω × Belief Ω → ℝ) :
    L τ α χ (fun p => c * F p) = c * L τ α χ F := by
  unfold L
  rw [integral_const_mul, integral_const_mul]; ring

lemma L_sum (F : Ω → Belief Ω × Belief Ω → ℝ) (hF : ∀ ω, Continuous (F ω)) :
    L τ α χ (fun p => ∑ ω, F ω p) = ∑ ω, L τ α χ (F ω) := by
  unfold L
  rw [integral_finsetSum _ (fun ω _ => int_diag τ (F ω) (hF ω)),
    integral_finsetSum _ (fun ω _ => int_pair χ (F ω) (hF ω)), Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]

lemma L_const (c : ℝ) : L τ α χ (fun _ => c) = c := by
  unfold L; simp; ring

lemma L_coord (μ₀ : Belief Ω) (hbar : ∀ ω, ∫ s, s.1 ω ∂τ = μ₀.1 ω) (hχ : χ ∈ Γset τ) (ω : Ω) :
    L τ α χ (fun p => p.1.1 ω) = μ₀.1 ω := by
  unfold L
  have hfst : (χ : Measure (Belief Ω × Belief Ω)).fst = τ := hχ
  have : ∫ p, p.1.1 ω ∂(χ : Measure (Belief Ω × Belief Ω)) = μ₀.1 ω := by
    rw [← hbar ω, ← hfst, Measure.fst, integral_map measurable_fst.aemeasurable
      (meas_coord ω).aestronglyMeasurable]
  simp only
  rw [hbar ω, this]; ring

lemma L_nonneg (F : Belief Ω × Belief Ω → ℝ) (hF : ∀ p, 0 ≤ F p) (hα : α ∈ Icc (0:ℝ) 1) :
    0 ≤ L τ α χ F := by
  unfold L
  have h1 : 0 ≤ ∫ s, F (s, s) ∂τ := integral_nonneg (fun s => hF (s, s))
  have h2 : 0 ≤ ∫ p, F p ∂(χ : Measure (Belief Ω × Belief Ω)) := integral_nonneg hF
  nlinarith [hα.1, hα.2]

end Lin

lemma Vc_eq_L (τ : Measure (Belief Ω)) (α : ℝ) (χ : Measure (Belief Ω × Belief Ω))
    (g : Belief Ω → Ω → ℝ) : Vc τ α χ g = L τ α χ (fun p => dot p.1.1 (g p.2)) := rfl

/-! ## Regularity gives a strict improvement away from the prior -/

noncomputable def constAgent (D : DecisionProblem Ω) (σ : PrivStrat D) : AgentStrat D :=
  ⟨σ.1.comap Prod.snd measurable_snd, by haveI := σ.2; exact Kernel.IsMarkovKernel.comap _ _⟩

lemma constAgent_profile (D : DecisionProblem Ω) (σ : PrivStrat D) (m : Belief Ω) :
    stratProfile D (constAgent D σ) m = payoffProfile D σ := rfl

/-- variable-weight mixture of two agent strategies -/
noncomputable def varMixK (D : DecisionProblem Ω) (φ : Belief Ω → ℝ) (hφ : Measurable φ)
    (σa σb : AgentStrat D) : Kernel (Belief Ω × D.Θ) D.A :=
  ⟨fun x => ENNReal.ofReal (φ x.1) • σa.1 x + ENNReal.ofReal (1 - φ x.1) • σb.1 x, by
    refine Measure.measurable_of_measurable_coe _ (fun A hA => ?_)
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    exact ((hφ.comp measurable_fst).ennreal_ofReal.mul (σa.1.measurable_coe hA)).add
      (((measurable_const.sub hφ).comp measurable_fst).ennreal_ofReal.mul
        (σb.1.measurable_coe hA))⟩

noncomputable def varMix (D : DecisionProblem Ω) (φ : Belief Ω → ℝ) (hφ : Measurable φ)
    (hφI : ∀ m, φ m ∈ Icc (0:ℝ) 1) (σa σb : AgentStrat D) : AgentStrat D :=
  ⟨varMixK D φ hφ σa σb, by
    haveI := σa.2; haveI := σb.2
    constructor; intro x; constructor
    show (ENNReal.ofReal (φ x.1) • σa.1 x + ENNReal.ofReal (1 - φ x.1) • σb.1 x) univ = 1
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, measure_univ, measure_univ,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add (hφI x.1).1
      (by linarith [(hφI x.1).2])]
    simp⟩

lemma varMix_profile (D : DecisionProblem Ω) (hD : D.IsAdmissible) (φ : Belief Ω → ℝ)
    (hφ : Measurable φ) (hφI : ∀ m, φ m ∈ Icc (0:ℝ) 1) (σa σb : AgentStrat D) (m : Belief Ω) :
    stratProfile D (varMix D φ hφ hφI σa σb) m =
      φ m • stratProfile D σa m + (1 - φ m) • stratProfile D σb m := by
  have := payoffProfile_mix D hD (privAt D σa m) (privAt D σb m) (φ m) (hφI m).1 (hφI m).2
  exact this

lemma realizable_convex (D : DecisionProblem Ω) (hD : D.IsAdmissible) :
    Convex ℝ {G : Belief Ω → Ω → ℝ | ∃ σ : AgentStrat D, stratProfile D σ = G} := by
  rintro _ ⟨σa, rfl⟩ _ ⟨σb, rfl⟩ a b ha hb hab
  refine ⟨varMix D (fun _ => a) measurable_const (fun _ => ⟨ha, by linarith⟩) σa σb, ?_⟩
  funext m
  have := varMix_profile D hD (fun _ => a) measurable_const (fun _ => ⟨ha, by linarith⟩) σa σb m
  rw [this, show 1 - a = b by linarith]
  rfl

lemma L_finsum {ι : Type} (τ : Measure (Belief Ω)) [IsProbabilityMeasure τ] (α : ℝ)
    (χ : ProbabilityMeasure (Belief Ω × Belief Ω)) (t : Finset ι)
    (F : ι → Belief Ω × Belief Ω → ℝ) (hF : ∀ i, Continuous (F i)) :
    L τ α χ (fun p => ∑ i ∈ t, F i p) = ∑ i ∈ t, L τ α χ (F i) := by
  unfold L
  rw [integral_finsetSum _ (fun i _ => int_diag τ (F i) (hF i)),
    integral_finsetSum _ (fun i _ => int_pair χ (F i) (hF i)), Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]

lemma payoffV_upper (D : DecisionProblem Ω) (hD : D.IsAdmissible) (τ : Measure (Belief Ω))
    [IsProbabilityMeasure τ] (α : ℝ) (hα : α ∈ Icc (0:ℝ) 1) (β : ReportStrat Ω)
    (σ : AgentStrat D) : payoffV D τ α β σ ≤ Ctot D := by
  obtain ⟨h1, h2⟩ := XY_bound D hD τ β σ
  unfold payoffV
  rw [abs_le] at h1 h2
  nlinarith [hα.1, hα.2, h1.2, h2.2]

/-- separation: finitely many continuous realizable maps covering `Γ` yield a robust strategy -/
lemma sep_lemma (τ : Measure (Belief Ω)) [IsProbabilityMeasure τ] (α : ℝ) (hα : α ∈ Icc (0:ℝ) 1)
    (D : DecisionProblem Ω) (hD : D.IsAdmissible) (U : ℝ) {I : Type}
    (g : I → Belief Ω → Ω → ℝ) (hgc : ∀ i, Continuous (g i))
    (hgR : ∀ i, ∃ σ : AgentStrat D, stratProfile D σ = g i)
    (hcov : ∀ χ ∈ Γset τ, ∃ i, U < Vc τ α (χ : Measure (Belief Ω × Belief Ω)) (g i)) :
    ∃ (σs : AgentStrat D) (c : ℝ), U < c ∧ ∀ β : ReportStrat Ω, c < payoffV D τ α β σs := by
  classical
  obtain ⟨t, ht⟩ := (Γ_compact τ).elim_finite_subcover
    (fun i => {χ : ProbabilityMeasure (Belief Ω × Belief Ω) |
      U < Vc τ α (χ : Measure (Belief Ω × Belief Ω)) (g i)})
    (fun i => isOpen_lt continuous_const (Vc_cont τ α (g i) (hgc i)))
    (fun χ hχ => by obtain ⟨i, hi⟩ := hcov χ hχ; exact mem_iUnion.2 ⟨i, hi⟩)
  set F : ProbabilityMeasure (Belief Ω × Belief Ω) → (t → ℝ) :=
    fun χ i => Vc τ α (χ : Measure (Belief Ω × Belief Ω)) (g i.1) with hF
  set K := F '' Γset τ with hK
  have hKc : IsCompact K :=
    (Γ_compact τ).image (continuous_pi fun i => Vc_cont τ α (g i.1) (hgc i.1))
  have hKconv : Convex ℝ K := by
    rintro _ ⟨χ₁, h₁, rfl⟩ _ ⟨χ₂, h₂, rfl⟩ a b ha hb hab
    obtain ⟨χ, hχ, hmix⟩ := Vc_mix τ α χ₁ χ₂ h₁ h₂ a b ha hb hab
    refine ⟨χ, hχ, ?_⟩
    funext i
    simp only [hF, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact hmix _ (hgc i.1)
  set C : Set (t → ℝ) := {v | ∀ i, v i ≤ U} with hC
  have hCc : IsClosed C := by
    have : C = ⋂ i, {v : t → ℝ | v i ≤ U} := by ext v; simp [hC]
    rw [this]; exact isClosed_iInter fun i => isClosed_le (continuous_apply i) continuous_const
  have hCconv : Convex ℝ C := by
    intro x hx y hy a b ha hb hab i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left (hx i) ha
    have h2 := mul_le_mul_of_nonneg_left (hy i) hb
    have : a * U + b * U = U := by rw [← add_mul, hab, one_mul]
    linarith
  have hdisj : Disjoint K C := by
    rw [Set.disjoint_left]
    rintro _ ⟨χ, hχ, rfl⟩ hCm
    obtain ⟨i, hi, hiU⟩ := mem_iUnion₂.1 (ht hχ)
    have := hCm ⟨i, hi⟩
    simp only [hF] at this
    exact absurd hiU (not_lt.2 this)
  obtain ⟨f, u, v, hfK, huv, hfC⟩ :=
    geometric_hahn_banach_compact_closed hKconv hKc hCconv hCc hdisj
  set e : t → (t → ℝ) := fun i => Pi.single i 1 with he
  have hfx : ∀ x : t → ℝ, f x = ∑ i, x i * f (e i) := by
    intro x
    have hx : x = ∑ i, x i • e i := by
      funext j; simp [he, Pi.single_apply]
    conv_lhs => rw [hx]
    rw [map_sum]
    simp [map_smul, smul_eq_mul]
  set lam : t → ℝ := fun i => -f (e i) with hlam
  have hconstC : (fun _ : t => U) ∈ C := fun i => le_refl _
  have hlam_nn : ∀ i, 0 ≤ lam i := by
    intro i
    by_contra hneg
    push Not at hneg
    have hfe : 0 < f (e i) := by simp only [hlam] at hneg; linarith
    have hv1 := hfC _ hconstC
    set T := (f (fun _ => U) - v) / f (e i) + 1 with hT
    have hTpos : 0 < T := by
      have : 0 < (f (fun _ => U) - v) / f (e i) := div_pos (by linarith) hfe
      linarith
    have hbC : (fun j => U - T * e i j) ∈ C := by
      intro j
      simp only [he, Pi.single_apply]
      split_ifs <;> nlinarith
    have hfb := hfC _ hbC
    have : f (fun j => U - T * e i j) = f (fun _ => U) - T * f (e i) := by
      have : (fun j => U - T * e i j) = (fun _ : t => U) - T • e i := by
        funext j; simp
      rw [this, map_sub, map_smul, smul_eq_mul]
    rw [this, hT] at hfb
    have : ((f (fun _ => U) - v) / f (e i) + 1) * f (e i) = f (fun _ => U) - v + f (e i) := by
      field_simp
    linarith
  set Λ := ∑ i, lam i with hΛ
  have hfconst : f (fun _ => U) = -(U * Λ) := by
    rw [hfx, hΛ, Finset.mul_sum, ← Finset.sum_neg_distrib]
    congr 1; funext i; simp only [hlam]; ring
  let β₀ : ReportStrat Ω := ⟨Kernel.const _ τ, inferInstance⟩
  have hχβ : ∀ β : ReportStrat Ω, (⟨τ ⊗ₘ β.1, by haveI := β.2; infer_instance⟩ :
      ProbabilityMeasure (Belief Ω × Belief Ω)) ∈ Γset τ := by
    intro β
    haveI := β.2
    show (τ ⊗ₘ β.1).fst = τ
    exact Measure.fst_compProd τ β.1
  have hΛpos : 0 < Λ := by
    rcases (Finset.sum_nonneg (fun i _ => hlam_nn i) : 0 ≤ Λ).lt_or_eq with h | h
    · exact h
    · exfalso
      have hz : ∀ i ∈ Finset.univ, lam i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hlam_nn i)).1 h.symm
      have hf0 : ∀ x, f x = 0 := by
        intro x; rw [hfx]
        refine Finset.sum_eq_zero (fun i _ => ?_)
        have := hz i (Finset.mem_univ _)
        simp only [hlam] at this
        rw [show f (e i) = 0 by linarith, mul_zero]
      have h1 := hfK _ ⟨_, hχβ β₀, rfl⟩
      have h2 := hfC _ hconstC
      rw [hf0] at h1 h2
      linarith
  have hmargin : ∀ χ ∈ Γset τ, -u / Λ < ∑ i, (lam i / Λ) * F χ i := by
    intro χ hχ
    have h1 := hfK _ ⟨χ, hχ, rfl⟩
    rw [hfx] at h1
    have : ∑ i, (lam i / Λ) * F χ i = (∑ i, lam i * F χ i) / Λ := by
      rw [Finset.sum_div]; congr 1; funext i; ring
    rw [this, div_lt_div_iff_of_pos_right hΛpos]
    have : ∑ i, F χ i * f (e i) = -∑ i, lam i * F χ i := by
      rw [← Finset.sum_neg_distrib]; congr 1; funext i; simp only [hlam]; ring
    linarith
  have hUmargin : U < -u / Λ := by
    have h2 := hfC _ hconstC
    rw [hfconst] at h2
    rw [lt_div_iff₀ hΛpos]
    linarith
  set c : t → ℝ := fun i => lam i / Λ with hc
  have hc_nn : ∀ i ∈ (Finset.univ : Finset t), 0 ≤ c i :=
    fun i _ => div_nonneg (hlam_nn i) hΛpos.le
  have hc_sum : ∑ i ∈ (Finset.univ : Finset t), c i = 1 := by
    simp only [hc]; rw [← Finset.sum_div, ← hΛ, div_self hΛpos.ne']
  have hgR' : ∀ i ∈ (Finset.univ : Finset t),
      g i.1 ∈ {G : Belief Ω → Ω → ℝ | ∃ σ : AgentStrat D, stratProfile D σ = G} :=
    fun i _ => hgR i.1
  obtain ⟨σs, hσs⟩ := (realizable_convex D hD).sum_mem hc_nn hc_sum hgR'
  refine ⟨σs, -u / Λ, hUmargin, fun β => ?_⟩
  haveI := β.2
  rw [payoffV_eq_Vc D hD τ α β σs, hσs, Vc_eq_L]
  have e1 : (fun p : Belief Ω × Belief Ω =>
      dot p.1.1 ((∑ i ∈ (Finset.univ : Finset t), c i • g i.1) p.2)) =
      fun p => ∑ i ∈ (Finset.univ : Finset t), c i * dot p.1.1 (g i.1 p.2) := by
    funext p
    unfold dot
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1; funext ω; congr 1; funext i; ring
  let χβ : ProbabilityMeasure (Belief Ω × Belief Ω) := ⟨τ ⊗ₘ β.1, inferInstance⟩
  have e2 := L_finsum τ α χβ (Finset.univ : Finset t)
    (fun i p => c i * dot p.1.1 (g i.1 p.2))
    (fun i => continuous_const.mul (cont_dot_pair _ (hgc i.1)))
  have e3 : ∀ i, L τ α (χβ : Measure (Belief Ω × Belief Ω))
      (fun p => c i * dot p.1.1 (g i.1 p.2)) = c i * F χβ i := by
    intro i; rw [L_smul]; rfl
  show -u / Λ < L τ α (χβ : Measure (Belief Ω × Belief Ω)) _
  rw [e1, e2]
  simp_rw [e3]
  exact hmargin χβ (hχβ β)

/-- `ℓ¹` size of a profile difference -/
def N1 (v : Ω → ℝ) : ℝ := ∑ ω, |v ω|

lemma N1_nonneg (v : Ω → ℝ) : 0 ≤ N1 v := Finset.sum_nonneg (fun ω _ => abs_nonneg _)

lemma cont_N1 : Continuous (N1 (Ω := Ω)) :=
  continuous_finsetSum _ (fun ω _ => (continuous_apply ω).abs)

lemma meas_N1 : Measurable (N1 (Ω := Ω)) := cont_N1.measurable

/-- continuous `[0,1]`-valued approximation of an indicator in `L¹` -/
lemma ind_approx (ν : Measure (Belief Ω)) [IsFiniteMeasure ν] (A : Set (Belief Ω))
    (hA : MeasurableSet A) (ε : ℝ) (hε : 0 < ε) :
    ∃ φ : Belief Ω → ℝ, Continuous φ ∧ (∀ m, φ m ∈ Icc (0:ℝ) 1) ∧
      ∫ m, |A.indicator (fun _ => (1:ℝ)) m - φ m| ∂ν ≤ ε := by
  have hint : Integrable (A.indicator (fun _ => (1:ℝ))) ν :=
    (integrable_const (1:ℝ)).indicator hA
  obtain ⟨g, hg, hgi⟩ := hint.exists_boundedContinuous_integral_sub_le hε
  refine ⟨fun m => max 0 (min 1 (g m)), ?_, fun m => ⟨le_max_left _ _, ?_⟩, ?_⟩
  · exact continuous_const.max (continuous_const.min g.continuous)
  · exact max_le zero_le_one (min_le_left _ _)
  · refine le_trans (integral_mono_of_nonneg (Filter.Eventually.of_forall fun m => abs_nonneg _)
      ?_ (Filter.Eventually.of_forall fun m => ?_)) hg
    · exact (hint.sub hgi).norm
    · simp only [Real.norm_eq_abs]
      by_cases hm : m ∈ A
      · rw [Set.indicator_of_mem hm]
        rcases le_total (g m) 1 with h | h
        · rw [min_eq_right h]
          rcases le_total 0 (g m) with h' | h'
          · rw [max_eq_right h']
          · rw [max_eq_left h', abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - 0),
              abs_of_nonneg (by linarith)]; linarith
        · rw [min_eq_left h, max_eq_right zero_le_one, sub_self, abs_zero]; exact abs_nonneg _
      · rw [Set.indicator_of_notMem hm]
        rcases le_total 0 (g m) with h | h
        · rcases le_total (g m) 1 with h' | h'
          · rw [min_eq_right h', max_eq_right h]
          · rw [min_eq_left h', max_eq_right zero_le_one, zero_sub, abs_neg, zero_sub, abs_neg,
              abs_of_nonneg zero_le_one, abs_of_nonneg h]; exact h'
        · rw [min_eq_right (by linarith), max_eq_left h, sub_zero, abs_zero]
          exact abs_nonneg _

lemma N1_sub_le (C : ℝ) (x y : Ω → ℝ) (hx : ∀ ω, |x ω| ≤ C) (hy : ∀ ω, |y ω| ≤ C) :
    N1 (x - y) ≤ 2 * C * Fintype.card Ω := by
  unfold N1
  calc ∑ ω, |(x - y) ω| ≤ ∑ _ω : Ω, 2 * C := Finset.sum_le_sum (fun ω _ => by
        simp only [Pi.sub_apply]
        calc |x ω - y ω| ≤ |x ω| + |y ω| := abs_sub _ _
          _ ≤ 2 * C := by linarith [hx ω, hy ω])
    _ = 2 * C * Fintype.card Ω := by simp; ring

lemma N1_comb (a b : ℝ) (x y : Ω → ℝ) : N1 (a • x + b • y) ≤ |a| * N1 x + |b| * N1 y := by
  unfold N1
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun ω _ => ?_)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc |a * x ω + b * y ω| ≤ |a * x ω| + |b * y ω| := abs_add_le _ _
    _ = |a| * |x ω| + |b| * |y ω| := by rw [abs_mul, abs_mul]

lemma int_bdd (ν : Measure (Belief Ω)) [IsFiniteMeasure ν] (f : Belief Ω → ℝ) (hf : Measurable f)
    (K : ℝ) (h : ∀ m, |f m| ≤ K) : Integrable f ν :=
  Integrable.of_bound hf.aestronglyMeasurable K
    (Filter.Eventually.of_forall fun m => by rw [Real.norm_eq_abs]; exact h m)

/-- simple maps with realizable values are approximable by continuous realizable maps -/
lemma simple_approx (D : DecisionProblem Ω) (hD : D.IsAdmissible) (ν : Measure (Belief Ω))
    [IsFiniteMeasure ν] (m₀ : Belief Ω) (C : ℝ) (hC : 0 ≤ C) (F : Finset (Ω → ℝ)) :
    (∀ v ∈ F, ∃ ρ : PrivStrat D, payoffProfile D ρ = v) → (∀ v ∈ F, ∀ ω, |v ω| ≤ C) →
    ∀ (S : Belief Ω → Ω → ℝ), Measurable S → (∀ m, S m ∈ F) → ∀ ε > 0,
    ∃ g : Belief Ω → Ω → ℝ, Continuous g ∧ (∃ σ : AgentStrat D, stratProfile D σ = g) ∧
      (∀ m ω, |g m ω| ≤ C) ∧ ∫ m, N1 (S m - g m) ∂ν ≤ ε := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    intro _ _ S _ hS
    exact absurd (hS m₀) (Finset.notMem_empty _)
  | insert v F hvF ih =>
    intro hR hB S hSm hS ε hε
    obtain ⟨ρv, hρv⟩ := hR v (Finset.mem_insert_self _ _)
    have hvB := hB v (Finset.mem_insert_self _ _)
    by_cases hF : F = ∅
    · refine ⟨fun _ => v, continuous_const,
        ⟨constAgent D ρv, funext fun m => by rw [constAgent_profile, hρv]⟩,
        fun m ω => hvB ω, ?_⟩
      have : ∀ m, S m = v := fun m => by
        have := hS m; rw [hF] at this; simpa using this
      simp only [this, sub_self]
      simp [N1, hε.le]
    · obtain ⟨v', hv'⟩ := Finset.nonempty_iff_ne_empty.2 hF
      set A := S ⁻¹' {v} with hAdef
      have hA : MeasurableSet A := hSm (measurableSet_singleton v)
      set S' : Belief Ω → Ω → ℝ := fun m => if m ∈ A then v' else S m with hS'def
      have hS'm : Measurable S' := Measurable.ite hA measurable_const hSm
      have hS' : ∀ m, S' m ∈ F := by
        intro m
        simp only [hS'def]
        split_ifs with h
        · exact hv'
        · exact Finset.mem_of_mem_insert_of_ne (hS m) (fun he => h he)
      obtain ⟨g'', hg''c, ⟨σ'', hσ''⟩, hg''B, herr''⟩ :=
        ih (fun w hw => hR w (Finset.mem_insert_of_mem hw))
          (fun w hw => hB w (Finset.mem_insert_of_mem hw)) S' hS'm hS' (ε / 2) (by linarith)
      set M : ℝ := 2 * C * Fintype.card Ω + 1 with hM
      have hMpos : 0 < M := by positivity
      obtain ⟨φ, hφc, hφI, herrφ⟩ := ind_approx ν A hA (ε / (2 * M)) (by positivity)
      set g : Belief Ω → Ω → ℝ := fun m => φ m • v + (1 - φ m) • g'' m with hgdef
      refine ⟨g, (hφc.smul continuous_const).add ((continuous_const.sub hφc).smul hg''c),
        ⟨varMix D φ hφc.measurable hφI (constAgent D ρv) σ'', funext fun m => ?_⟩,
        fun m ω => ?_, ?_⟩
      · rw [varMix_profile D hD, constAgent_profile, hρv, hσ'']
      · simp only [hgdef, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have h1 := (hφI m).1; have h2 := (hφI m).2
        have := hvB ω; have := hg''B m ω
        rw [abs_le] at *
        constructor <;> nlinarith
      · have hpt : ∀ m, N1 (S m - g m) ≤
            |A.indicator (fun _ => (1:ℝ)) m - φ m| * M + N1 (S' m - g'' m) := by
          intro m
          have hid : S m - g m = (A.indicator (fun _ => (1:ℝ)) m - φ m) • (v - S' m) +
              (1 - φ m) • (S' m - g'' m) := by
            by_cases hm : m ∈ A
            · have : S m = v := hm
              simp only [hgdef, hS'def, if_pos hm, Set.indicator_of_mem hm, this]
              funext ω; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
            · simp only [hgdef, hS'def, if_neg hm, Set.indicator_of_notMem hm]
              funext ω; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          rw [hid]
          refine (N1_comb _ _ _ _).trans ?_
          have hb1 : N1 (v - S' m) ≤ M := by
            have := N1_sub_le C v (S' m) hvB (fun ω => hB _ (Finset.mem_insert_of_mem (hS' m)) ω)
            linarith
          have hb2 : |1 - φ m| ≤ 1 := by
            rw [abs_le]; constructor <;> linarith [(hφI m).1, (hφI m).2]
          have := N1_nonneg (S' m - g'' m)
          have := abs_nonneg (A.indicator (fun _ => (1:ℝ)) m - φ m)
          nlinarith
        have hφm : Measurable φ := hφc.measurable
        have hindm : Measurable (fun m => |A.indicator (fun _ => (1:ℝ)) m - φ m|) :=
          ((measurable_const.indicator hA).sub hφm).abs
        have hI1 : Integrable (fun m => |A.indicator (fun _ => (1:ℝ)) m - φ m|) ν :=
          int_bdd ν _ hindm 1 (fun m => by
            rw [abs_abs, abs_le]
            by_cases hm : m ∈ A
            · rw [Set.indicator_of_mem hm]; constructor <;> linarith [(hφI m).1, (hφI m).2]
            · rw [Set.indicator_of_notMem hm]; constructor <;> linarith [(hφI m).1, (hφI m).2])
        have hI2 : Integrable (fun m => N1 (S' m - g'' m)) ν :=
          int_bdd ν _ (meas_N1.comp (hS'm.sub hg''c.measurable)) (2 * C * Fintype.card Ω)
            (fun m => by
              rw [abs_of_nonneg (N1_nonneg _)]
              exact N1_sub_le C _ _ (fun ω => hB _ (Finset.mem_insert_of_mem (hS' m)) ω)
                (fun ω => hg''B m ω))
        calc ∫ m, N1 (S m - g m) ∂ν
            ≤ ∫ m, (|A.indicator (fun _ => (1:ℝ)) m - φ m| * M + N1 (S' m - g'' m)) ∂ν :=
              integral_mono_of_nonneg (Filter.Eventually.of_forall fun m => N1_nonneg _)
                ((hI1.mul_const M).add hI2) (Filter.Eventually.of_forall hpt)
          _ = (∫ m, |A.indicator (fun _ => (1:ℝ)) m - φ m| ∂ν) * M +
                ∫ m, N1 (S' m - g'' m) ∂ν := by
              rw [integral_add (hI1.mul_const M) hI2, integral_mul_const]
          _ ≤ ε / (2 * M) * M + ε / 2 := by
              have := mul_le_mul_of_nonneg_right herrφ hMpos.le
              linarith
          _ = ε := by field_simp; ring

lemma N1_le_norm (v : Ω → ℝ) : N1 v ≤ Fintype.card Ω * ‖v‖ := by
  unfold N1
  calc ∑ ω, |v ω| ≤ ∑ _ω : Ω, ‖v‖ := Finset.sum_le_sum (fun ω _ => by
        rw [← Real.norm_eq_abs]; exact norm_le_pi_norm v ω)
    _ = Fintype.card Ω * ‖v‖ := by simp

lemma N1_triangle (a b c : Ω → ℝ) : N1 (a - c) ≤ N1 (a - b) + N1 (b - c) := by
  unfold N1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun ω _ => ?_)
  simp only [Pi.sub_apply]
  exact abs_sub_le _ _ _

noncomputable def Cb (D : DecisionProblem Ω) : ℝ := ∑ ω, |Cw D ω|

lemma Cb_nonneg (D : DecisionProblem Ω) : 0 ≤ Cb D :=
  Finset.sum_nonneg (fun ω _ => abs_nonneg _)

lemma g_bound' (D : DecisionProblem Ω) (hD : D.IsAdmissible) (σ : AgentStrat D) (m : Belief Ω)
    (ω : Ω) : |stratProfile D σ m ω| ≤ Cb D :=
  (g_bound D hD σ m ω).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun ω => |Cw D ω|) (fun ω _ => abs_nonneg _) (Finset.mem_univ ω)))

/-- realizable maps are `L¹`-approximable by continuous realizable maps -/
lemma realizable_approx (D : DecisionProblem Ω) (hD : D.IsAdmissible) (ν : Measure (Belief Ω))
    [IsFiniteMeasure ν] (m₀ : Belief Ω) (σ : AgentStrat D) (ε : ℝ) (hε : 0 < ε) :
    ∃ g : Belief Ω → Ω → ℝ, Continuous g ∧ (∃ σ' : AgentStrat D, stratProfile D σ' = g) ∧
      (∀ m ω, |g m ω| ≤ Cb D) ∧ ∫ m, N1 (stratProfile D σ m - g m) ∂ν ≤ ε := by
  classical
  set G := stratProfile D σ with hGdef
  have hG : Measurable G := g_meas D hD σ
  have hGB : ∀ m ω, |G m ω| ≤ Cb D := g_bound' D hD σ
  set y₀ := G m₀ with hy₀
  have h₀ : y₀ ∈ range G := ⟨m₀, rfl⟩
  have hnorm : ∀ v : Ω → ℝ, (∀ ω, |v ω| ≤ Cb D) → ‖v‖ ≤ Cb D := fun v hv =>
    (pi_norm_le_iff_of_nonneg (Cb_nonneg D)).2 (fun ω => by rw [Real.norm_eq_abs]; exact hv ω)
  have hrangeB : ∀ v ∈ range G, ∀ ω, |v ω| ≤ Cb D := by
    rintro _ ⟨m, rfl⟩ ω; exact hGB m ω
  have hi : HasFiniteIntegral (fun x => G x - y₀) ν := by
    refine (Integrable.of_bound (hG.sub measurable_const).aestronglyMeasurable (2 * Cb D)
      (Filter.Eventually.of_forall fun x => ?_)).hasFiniteIntegral
    refine (norm_sub_le _ _).trans ?_
    have := hnorm _ (hGB x); have := hnorm _ (hGB m₀); linarith
  have hlim := SimpleFunc.tendsto_approxOn_L1_enorm hG h₀
    (Filter.Eventually.of_forall fun x => subset_closure ⟨x, rfl⟩) hi
  set δ := ε / (2 * (Fintype.card Ω + 1)) with hδ
  have hδpos : 0 < δ := by positivity
  obtain ⟨n, hn⟩ := (ENNReal.tendsto_nhds_zero.1 hlim (ENNReal.ofReal δ)
    (ENNReal.ofReal_pos.2 hδpos)).exists
  set Sn := SimpleFunc.approxOn G hG (range G) y₀ h₀ n with hSn
  have hSnmem : ∀ x, Sn x ∈ range G := fun x => SimpleFunc.approxOn_mem hG h₀ n x
  have hSnB : ∀ x ω, |Sn x ω| ≤ Cb D := fun x ω => hrangeB _ (hSnmem x) ω
  -- error of the simple approximation
  have hint1 : Integrable (fun x => ‖Sn x - G x‖) ν :=
    int_bdd ν _ ((Sn.measurable.sub hG).norm) (2 * Cb D) (fun x => by
      rw [abs_of_nonneg (norm_nonneg _)]
      refine (norm_sub_le _ _).trans ?_
      have := hnorm _ (hSnB x); have := hnorm _ (hGB x); linarith)
  have hS1 : ∫ x, ‖Sn x - G x‖ ∂ν ≤ δ := by
    have := integral_norm_eq_lintegral_enorm (μ := ν) (f := fun x => Sn x - G x)
      (Sn.measurable.sub hG).aestronglyMeasurable
    rw [this]
    exact ENNReal.toReal_le_of_le_ofReal hδpos.le hn
  have hS2 : ∫ x, N1 (G x - Sn x) ∂ν ≤ Fintype.card Ω * δ := by
    calc ∫ x, N1 (G x - Sn x) ∂ν ≤ ∫ x, (Fintype.card Ω : ℝ) * ‖Sn x - G x‖ ∂ν := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => N1_nonneg _)
            (hint1.const_mul _) (Filter.Eventually.of_forall fun x => ?_)
          refine (N1_le_norm _).trans ?_
          rw [norm_sub_rev]
      _ = Fintype.card Ω * ∫ x, ‖Sn x - G x‖ ∂ν := integral_const_mul _ _
      _ ≤ Fintype.card Ω * δ := mul_le_mul_of_nonneg_left hS1 (by positivity)
  obtain ⟨g, hgc, hgR, hgB, herr⟩ := simple_approx D hD ν m₀ (Cb D) (Cb_nonneg D) Sn.range
    (fun v hv => by
      obtain ⟨m, hm⟩ := hSnmem (Classical.choose (SimpleFunc.mem_range.1 hv))
      have := Classical.choose_spec (SimpleFunc.mem_range.1 hv)
      exact ⟨privAt D σ m, by rw [← this, ← hm]; rfl⟩)
    (fun v hv ω => by
      obtain ⟨x, rfl⟩ := SimpleFunc.mem_range.1 hv; exact hSnB x ω)
    Sn Sn.measurable (fun m => SimpleFunc.mem_range_self _ _) (ε / 2) (by linarith)
  refine ⟨g, hgc, hgR, hgB, ?_⟩
  have hI1 : Integrable (fun x => N1 (G x - Sn x)) ν :=
    int_bdd ν _ (meas_N1.comp (hG.sub Sn.measurable)) (2 * Cb D * Fintype.card Ω) (fun x => by
      rw [abs_of_nonneg (N1_nonneg _)]; exact N1_sub_le _ _ _ (hGB x) (hSnB x))
  have hI2 : Integrable (fun x => N1 (Sn x - g x)) ν :=
    int_bdd ν _ (meas_N1.comp (Sn.measurable.sub hgc.measurable)) (2 * Cb D * Fintype.card Ω)
      (fun x => by rw [abs_of_nonneg (N1_nonneg _)]; exact N1_sub_le _ _ _ (hSnB x) (hgB x))
  calc ∫ m, N1 (G m - g m) ∂ν ≤ ∫ m, (N1 (G m - Sn m) + N1 (Sn m - g m)) ∂ν :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => N1_nonneg _)
          (hI1.add hI2) (Filter.Eventually.of_forall fun x => N1_triangle _ _ _)
    _ = ∫ m, N1 (G m - Sn m) ∂ν + ∫ m, N1 (Sn m - g m) ∂ν := integral_add hI1 hI2
    _ ≤ Fintype.card Ω * δ + ε / 2 := add_le_add hS2 herr
    _ ≤ ε := by
        have : (Fintype.card Ω : ℝ) * δ ≤ ε / 2 := by
          rw [hδ, ← mul_div_assoc, div_le_iff₀ (by positivity)]
          nlinarith [hε]
        linarith

lemma dot_N1 (s : Belief Ω) (w : Ω → ℝ) : |dot s.1 w| ≤ N1 w := by
  unfold dot N1
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ω _ => ?_)
  rw [abs_mul, abs_of_nonneg (coord_mem s ω).1]
  have := abs_nonneg (w ω)
  nlinarith [(coord_mem s ω).2]

lemma dot_sub (s : Belief Ω) (v w : Ω → ℝ) : dot s.1 v - dot s.1 w = dot s.1 (v - w) := by
  unfold dot; rw [← Finset.sum_sub_distrib]; congr 1; funext ω; simp only [Pi.sub_apply]; ring

lemma N1_bdd (C : ℝ) (v : Ω → ℝ) (hv : ∀ ω, |v ω| ≤ C) : N1 v ≤ C * Fintype.card Ω := by
  unfold N1
  calc ∑ ω, |v ω| ≤ ∑ _ω : Ω, C := Finset.sum_le_sum (fun ω _ => hv ω)
    _ = C * Fintype.card Ω := by simp; ring

lemma Vc_approx (τ : Measure (Belief Ω)) [IsProbabilityMeasure τ] (α : ℝ) (hα : α ∈ Icc (0:ℝ) 1)
    (χ : Measure (Belief Ω × Belief Ω)) [IsProbabilityMeasure χ] (g g' : Belief Ω → Ω → ℝ)
    (hg : Measurable g) (hg' : Measurable g') (C : ℝ) (hgB : ∀ m ω, |g m ω| ≤ C)
    (hg'B : ∀ m ω, |g' m ω| ≤ C) :
    Vc τ α χ g - Vc τ α χ g' ≤ ∫ m, N1 (g m - g' m) ∂(τ + χ.snd) := by
  have hdm : ∀ h : Belief Ω → Ω → ℝ, Measurable h → Measurable (fun s : Belief Ω => dot s.1 (h s)) :=
    fun h hh => by
      unfold dot
      exact Finset.measurable_sum _ (fun ω _ => (meas_coord ω).mul ((measurable_pi_apply ω).comp hh))
  have hdb : ∀ h : Belief Ω → Ω → ℝ, (∀ m ω, |h m ω| ≤ C) → ∀ (p m : Belief Ω), |dot p.1 (h m)| ≤ C * Fintype.card Ω :=
    fun h hh p m => (dot_N1 p (h m)).trans (N1_bdd C _ (hh m))
  have hpm : ∀ h : Belief Ω → Ω → ℝ, Measurable h →
      Measurable (fun p : Belief Ω × Belief Ω => dot p.1.1 (h p.2)) := fun h hh =>
    meas_dot_pair h (fun ω => (measurable_pi_apply ω).comp hh)
  have hNm : Measurable (fun m => N1 (g m - g' m)) := meas_N1.comp (hg.sub hg')
  have hNb : ∀ m, |N1 (g m - g' m)| ≤ 2 * C * Fintype.card Ω := fun m => by
    rw [abs_of_nonneg (N1_nonneg _)]; exact N1_sub_le C _ _ (hgB m) (hg'B m)
  haveI : IsFiniteMeasure (χ.snd) := inferInstance
  have hiτ : ∀ h : Belief Ω → Ω → ℝ, Measurable h → (∀ m ω, |h m ω| ≤ C) →
      Integrable (fun s : Belief Ω => dot s.1 (h s)) τ := fun h hh hb =>
    int_bdd τ _ (hdm h hh) _ (fun s => hdb h hb s s)
  have hiχ : ∀ h : Belief Ω → Ω → ℝ, Measurable h → (∀ m ω, |h m ω| ≤ C) →
      Integrable (fun p : Belief Ω × Belief Ω => dot p.1.1 (h p.2)) χ := fun h hh hb =>
    Integrable.of_bound (hpm h hh).aestronglyMeasurable _
      (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hdb h hb p.1 p.2)
  set a := ∫ m, N1 (g m - g' m) ∂τ with ha
  set b := ∫ m, N1 (g m - g' m) ∂(χ.snd) with hb
  have ha0 : 0 ≤ a := integral_nonneg (fun m => N1_nonneg _)
  have hb0 : 0 ≤ b := integral_nonneg (fun m => N1_nonneg _)
  have hX : ∫ s, dot s.1 (g s) ∂τ - ∫ s, dot s.1 (g' s) ∂τ ≤ a := by
    rw [← integral_sub (hiτ g hg hgB) (hiτ g' hg' hg'B)]
    refine integral_mono (((hiτ g hg hgB).sub (hiτ g' hg' hg'B)))
      (int_bdd τ _ hNm _ hNb) (fun s => ?_)
    simp only
    rw [dot_sub]
    exact (le_abs_self _).trans (dot_N1 s _)
  have hY : ∫ p, dot p.1.1 (g p.2) ∂χ - ∫ p, dot p.1.1 (g' p.2) ∂χ ≤ b := by
    rw [← integral_sub (hiχ g hg hgB) (hiχ g' hg' hg'B)]
    have hb' : b = ∫ p, N1 (g p.2 - g' p.2) ∂χ := by
      rw [hb, Measure.snd, integral_map measurable_snd.aemeasurable hNm.aestronglyMeasurable]
    rw [hb']
    refine integral_mono ((hiχ g hg hgB).sub (hiχ g' hg' hg'B))
      (Integrable.of_bound (hNm.comp measurable_snd).aestronglyMeasurable _
        (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hNb p.2))
      (fun p => ?_)
    simp only
    rw [dot_sub]
    exact (le_abs_self _).trans (dot_N1 p.1 _)
  have hsum : ∫ m, N1 (g m - g' m) ∂(τ + χ.snd) = a + b :=
    integral_add_measure (int_bdd τ _ hNm _ hNb) (int_bdd _ _ hNm _ hNb)
  rw [hsum]
  unfold Vc
  have h1 := hα.1; have h2 := hα.2
  have : α * ∫ s, dot s.1 (g s) ∂τ + (1 - α) * ∫ p, dot p.1.1 (g p.2) ∂χ -
      (α * ∫ s, dot s.1 (g' s) ∂τ + (1 - α) * ∫ p, dot p.1.1 (g' p.2) ∂χ) =
      α * (∫ s, dot s.1 (g s) ∂τ - ∫ s, dot s.1 (g' s) ∂τ) +
        (1 - α) * (∫ p, dot p.1.1 (g p.2) ∂χ - ∫ p, dot p.1.1 (g' p.2) ∂χ) := by ring
  rw [this]
  have e1 := mul_le_mul_of_nonneg_left hX h1
  have e2 := mul_le_mul_of_nonneg_left hY (by linarith : (0:ℝ) ≤ 1 - α)
  nlinarith

theorem main (D : DecisionProblem Ω) (hD : D.IsAdmissible) (μ₀ : Belief Ω) (τ : Measure (Belief Ω))
    (hτ : IsAdviserInfo μ₀ τ) (α : ℝ) (hα : α ∈ Icc (0 : ℝ) 1) :
    ∃ β : ReportStrat Ω, (∀ σ : AgentStrat D, payoffV D τ α β σ ≤ optValue D τ α) ∧
      ∀ σs : AgentStrat D, IsOptimal D τ α σs →
        ∀ (σ : AgentStrat D) (β' : ReportStrat Ω),
          payoffV D τ α β σ ≤ payoffV D τ α β σs ∧ payoffV D τ α β σs ≤ payoffV D τ α β' σs := by
  classical
  obtain ⟨hprob, hpos, hbar⟩ := hτ
  haveI : Nonempty (Belief Ω) := ⟨μ₀⟩
  set V := optValue D τ α with hV
  let β₀ : ReportStrat Ω := ⟨Kernel.const _ τ, inferInstance⟩
  haveI : Nonempty (ReportStrat Ω) := ⟨β₀⟩
  have hbddB : ∀ σ : AgentStrat D, BddBelow (Set.range fun β : ReportStrat Ω => payoffV D τ α β σ) :=
    fun σ => ⟨-Ctot D, by rintro _ ⟨β, rfl⟩; exact payoffV_lower D hD τ α hα β σ⟩
  have hbddA : BddAbove (Set.range fun σ : AgentStrat D => worstCase D τ α σ) := by
    refine ⟨Ctot D, ?_⟩
    rintro _ ⟨σ, rfl⟩
    exact le_trans (ciInf_le (hbddB σ) β₀) (payoffV_upper D hD τ α hα β₀ σ)
  have key : ∃ β : ReportStrat Ω, ∀ σ : AgentStrat D, payoffV D τ α β σ ≤ V := by
    by_contra hcon
    push Not at hcon
    have hloc : ∀ i : Γset τ, ∃ g : Belief Ω → Ω → ℝ, Continuous g ∧
        (∃ σ' : AgentStrat D, stratProfile D σ' = g) ∧
        V < Vc τ α (i.1 : Measure (Belief Ω × Belief Ω)) g := by
      intro i
      set χ := (i.1 : Measure (Belief Ω × Belief Ω)) with hχ
      let β : ReportStrat Ω := ⟨χ.condKernel, inferInstance⟩
      haveI := β.2
      have hfst : χ.fst = τ := i.2
      have hd : τ ⊗ₘ β.1 = χ := by
        have := Measure.disintegrate χ χ.condKernel
        rwa [hfst] at this
      obtain ⟨σ, hσ⟩ := hcon β
      rw [payoffV_eq_Vc D hD τ α β σ, hd] at hσ
      set gap := Vc τ α χ (stratProfile D σ) - V with hgap
      have hgap0 : 0 < gap := by rw [hgap]; linarith
      obtain ⟨g, hgc, hgR, hgB, herr⟩ :=
        realizable_approx D hD (τ + χ.snd) μ₀ σ (gap / 2) (by linarith)
      have := Vc_approx τ α hα χ (stratProfile D σ) g (g_meas D hD σ) hgc.measurable (Cb D)
        (g_bound' D hD σ) hgB
      exact ⟨g, hgc, hgR, by linarith⟩
    choose g hgc hgR hgV using hloc
    obtain ⟨σs, c, hVc, hpay⟩ := sep_lemma τ α hα D hD V g hgc hgR
      (fun χ hχ => ⟨⟨χ, hχ⟩, hgV ⟨χ, hχ⟩⟩)
    have hws : c ≤ worstCase D τ α σs := le_ciInf (fun β => (hpay β).le)
    have hopt : worstCase D τ α σs ≤ V := le_ciSup hbddA σs
    linarith
  obtain ⟨β, hβ⟩ := key
  refine ⟨β, hβ, fun σs hσs σ β' => ?_⟩
  haveI : Nonempty (AgentStrat D) := ⟨σs⟩
  have hws : worstCase D τ α σs = V :=
    le_antisymm (le_ciSup hbddA σs) (ciSup_le hσs)
  have h1 : V ≤ payoffV D τ α β σs := by
    rw [← hws]; exact ciInf_le (hbddB σs) β
  have h2 : V ≤ payoffV D τ α β' σs := by
    rw [← hws]; exact ciInf_le (hbddB σs) β'
  exact ⟨(hβ σ).trans h1, (hβ σs).trans h2⟩

end Lemma4

open RobustTrust in
theorem solution {Ω : Type} [Fintype Ω] (D : DecisionProblem Ω) (hD : D.IsAdmissible) (μ₀ : Belief Ω) (τ : Measure (Belief Ω))
    (hτ : IsAdviserInfo μ₀ τ) (α : ℝ) (hα : α ∈ Icc (0 : ℝ) 1) :
    ∃ β : ReportStrat Ω, (∀ σ : AgentStrat D, payoffV D τ α β σ ≤ optValue D τ α) ∧
      ∀ σs : AgentStrat D, IsOptimal D τ α σs →
        ∀ (σ : AgentStrat D) (β' : ReportStrat Ω),
          payoffV D τ α β σ ≤ payoffV D τ α β σs ∧ payoffV D τ α β σs ≤ payoffV D τ α β' σs :=
  Lemma4.main D hD μ₀ τ hτ α hα
