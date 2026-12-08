-- Prove2me | solution 1 for MinimaxATE.Learnability.theorem_1_8
-- status  : ACCEPTED   (disprove)
-- author  : @pets
-- created : 2026-12-08T03:57:34.893336+00:00
-- url     : https://prove2.me/submissions/81d6fbfc-fb45-48a6-8944-3f4bfdfaf371

import Definitions.hex_83.hex_5a.Def_MinimaxATE_Learnability_DRScore
import Definitions.hex_ac.hex_3b.Def_MinimaxATE_Learnability_FatDims
import Definitions.hex_8d.hex_33.Def_MinimaxATE_Learnability_Model
import Definitions.hex_89.hex_fd.Def_MinimaxATE_Learnability_SampleComplexity
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Moments.SubGaussian

section HiddenProofPart0
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-- Conditional indicator factorization implies a product of the conditional laws.
The original sample space and the conditioning space need not be standard Borel. -/
theorem condDistrib_compProd_factor_of_indicators
    {Ω X T Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace T]
    [MeasurableSpace Y] [StandardBorelSpace T] [Nonempty T] [StandardBorelSpace Y] [Nonempty Y]
    {μ : Measure Ω} [IsFiniteMeasure μ] {x : Ω → X} {t : Ω → T} {y : Ω → Y}
    (hx : Measurable x) (ht : Measurable t) (hy : Measurable y)
    (h : ∀ (A : Set T) (B : Set Y), MeasurableSet A → MeasurableSet B →
      condExp (MeasurableSpace.comap x inferInstance) μ
          (((fun w => (t w, y w)) ⁻¹' (A ×ˢ B)).indicator (fun _ => (1 : ℝ)))
        =ᵐ[μ] fun w =>
          condExp (MeasurableSpace.comap x inferInstance) μ
              ( (t ⁻¹' A).indicator (fun _ => (1 : ℝ))) w *
          condExp (MeasurableSpace.comap x inferInstance) μ
              ( (y ⁻¹' B).indicator (fun _ => (1 : ℝ))) w) :
    μ.map (fun w => (x w, t w, y w)) =
      (μ.map x) ⊗ₘ (condDistrib t x μ ×ₖ condDistrib y x μ) := by
  rw [← compProd_map_condDistrib (Y := fun w => (t w, y w)) (X := x) (ht.prodMk hy).aemeasurable]
  apply Measure.ext_prod₃
  intro S A B hS hA hB
  rw [Measure.compProd_apply_prod hS (hA.prod hB), Measure.compProd_apply_prod hS (hA.prod hB)]
  apply lintegral_congr_ae
  apply ae_restrict_of_ae
  apply (ae_map_iff hx.aemeasurable (measurableSet_eq_fun
    (Kernel.measurable_coe _ (hA.prod hB))
    (Kernel.measurable_coe _ (hA.prod hB)))).mpr
  filter_upwards [h A B hA hB, condDistrib_ae_eq_condExp hx (ht.prodMk hy) (hA.prod hB),
    condDistrib_ae_eq_condExp hx ht hA, condDistrib_ae_eq_condExp hx hy hB] with w hw h₁ h₂ h₃
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [Kernel.prod_apply_prod, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, ← measureReal_def]
  rw [h₁, h₂, h₃, hw]

private theorem kernel_prod_eq_compProd_comap_fst {X T Y : Type*}
    [MeasurableSpace X] [MeasurableSpace T] [MeasurableSpace Y]
    (k : Kernel X T) (l : Kernel X Y) [IsMarkovKernel k] [IsMarkovKernel l] :
    k ×ₖ l = k ⊗ₖ (l.comap Prod.fst measurable_fst) := by
  ext x : 1
  apply Measure.ext_prod
  intro s t hs ht
  rw [Kernel.prod_apply_prod, Kernel.compProd_apply_prod hs ht]
  simp [Kernel.comap_apply, mul_comm]

/-- After an indicator-factorization argument, the outcome-pair kernel is not
changed by appending treatment to the conditioning covariates. -/
theorem condDistrib_ae_of_factored_law
    {Ω X T Y : Type*} [MeasurableSpace Ω] [mX : MeasurableSpace X] [mT : MeasurableSpace T]
    [MeasurableSpace Y] [StandardBorelSpace T] [Nonempty T] [StandardBorelSpace Y] [Nonempty Y]
    {μ : Measure Ω} [IsFiniteMeasure μ] {x : Ω → X} {t : Ω → T} {y : Ω → Y}
    (hx : Measurable x) (ht : Measurable t) (hy : Measurable y)
    (h : μ.map (fun w => (x w, t w, y w)) =
       (μ.map x) ⊗ₘ (condDistrib t x μ ×ₖ condDistrib y x μ)) :
    condDistrib y (fun w => (x w, t w)) μ =ᵐ[μ.map (fun w => (x w, t w))]
      @Kernel.comap X Y mX _ (X × T) (mX.prod mT) (condDistrib y x μ) Prod.fst (@measurable_fst X T mX mT) := by
  apply condDistrib_ae_eq_of_measure_eq_compProd _ hy.aemeasurable
  rw [← compProd_map_condDistrib (Y := t) (X := x) ht.aemeasurable,
    ← Measure.compProd_assoc, ← kernel_prod_eq_compProd_comap_fst, ← h]
  rw [Measure.map_map (MeasurableEquiv.measurable _) (hx.prodMk (ht.prodMk hy))]
  rfl



open MeasureTheory ProbabilityTheory

/-- A covariate-only property that holds almost everywhere in an arm also holds
almost everywhere under the covariate law if that arm has positive conditional
probability. The property need not itself be measurable. -/
theorem ae_of_compProd_ae_of_positive {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    {μ : Measure X} [SFinite μ] {κ : Kernel X Z} [IsSFiniteKernel κ]
    {s : Set Z} {P : X → Prop}
    (hpos : ∀ᵐ x ∂μ, κ x s ≠ 0)
    (hP : ∀ᵐ z ∂(μ ⊗ₘ κ), z.2 ∈ s → P z.1) :
    ∀ᵐ x ∂μ, P x := by
  filter_upwards [hpos, Measure.ae_ae_of_ae_compProd hP] with x hx h
  by_contra hbad
  apply hx
  have hnull : ∀ᵐ z ∂κ x, z ∉ s := h.mono (fun _ hz hzs => hbad (hz hzs))
  simpa only [not_not, Set.setOf_mem_eq] using (ae_iff.mp hnull)
  


open MeasureTheory
namespace MinimaxATE.Learnability

/-- Population score with the conditional nuisance values substituted for the observed data. -/
noncomputable def populationDR (p m0 m1 q a b : ℝ) : ℝ :=
  b - a + p * (m1 - b) / q - (1 - p) * (m0 - a) / (1 - q)

theorem dr_algebra (p m0 m1 q a b : ℝ) (hq : q ≠ 0) (h1q : 1 - q ≠ 0) :
    populationDR p m0 m1 q a b - (m1 - m0) =
      (p - q) * ((m1 - b) / q + (m0 - a) / (1 - q)) := by
  unfold populationDR
  field_simp
  <;> ring

private theorem dr_pointwise_bound (p m0 m1 q a b c : ℝ) (hc : 0 < c)
    (hq : c ≤ q) (h1q : c ≤ 1 - q) :
    |populationDR p m0 m1 q a b - (m1 - m0)| ≤
      (1 / c) * (|p - q| * |m0 - a| + |p - q| * |m1 - b|) := by
  have hqp : 0 < q := hc.trans_le hq
  have h1qp : 0 < 1 - q := hc.trans_le h1q
  rw [dr_algebra _ _ _ _ _ _ hqp.ne' h1qp.ne', abs_mul]
  calc
    _ ≤ |p - q| * (|(m1 - b) / q| + |(m0 - a) / (1 - q)|) :=
      mul_le_mul_of_nonneg_left (abs_add_le ..) (abs_nonneg _)
    _ = |p - q| * (|m1 - b| / q + |m0 - a| / (1 - q)) := by
      simp only [abs_div, abs_of_pos hqp, abs_of_pos h1qp]
    _ ≤ |p - q| * (|m1 - b| / c + |m0 - a| / c) := by
      gcongr
    _ = _ := by ring

/-- An integrated version independent of the statistical identification argument. -/
theorem dr_integral_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (p m0 m1 q a b : Ω → ℝ) (c : ℝ) (hc : 0 < c)
    (hq : ∀ᵐ w ∂μ, c ≤ q w ∧ c ≤ 1 - q w)
    (h0 : Integrable (fun w => |p w - q w| * |m0 w - a w|) μ)
    (h1 : Integrable (fun w => |p w - q w| * |m1 w - b w|) μ)
    (hD : Integrable (fun w => populationDR (p w) (m0 w) (m1 w) (q w) (a w) (b w)) μ)
    (hA : Integrable (fun w => m1 w - m0 w) μ) :
    |(∫ w, populationDR (p w) (m0 w) (m1 w) (q w) (a w) (b w) ∂μ)
        - ∫ w, (m1 w - m0 w) ∂μ| ≤
      (1 / c) * ((∫ w, |p w - q w| * |m0 w - a w| ∂μ)
        + ∫ w, |p w - q w| * |m1 w - b w| ∂μ) := by
  rw [← integral_sub hD hA]
  calc
    _ ≤ ∫ w, |populationDR (p w) (m0 w) (m1 w) (q w) (a w) (b w) - (m1 w - m0 w)| ∂μ :=
      abs_integral_le_integral_abs
    _ ≤ ∫ w, (1 / c) * (|p w - q w| * |m0 w - a w| + |p w - q w| * |m1 w - b w|) ∂μ := by
      apply integral_mono_ae (hD.sub hA).abs ((h0.add h1).const_mul _)
      filter_upwards [hq] with w hw
      exact dr_pointwise_bound _ _ _ _ _ _ _ hc hw.1 hw.2
    _ = _ := by rw [integral_const_mul, integral_add h0 h1]

end MinimaxATE.Learnability


open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace MinimaxATE.Learnability

variable {X : Type*} [MeasurableSpace X]

abbrev tx (w : FullData X) := w.2.1
abbrev ypair (w : FullData X) : ℝ × ℝ := w.2.2
abbrev txpart (w : FullData X) : X × Bool := (w.1, w.2.1)

theorem dr_joint_factor (D : Study X) (hU : Unconfounded D) :
    (D : Measure (FullData X)) =
      ((D : Measure (FullData X)).map Prod.fst) ⊗ₘ
        (condDistrib tx Prod.fst (D : Measure (FullData X)) ×ₖ
          condDistrib ypair Prod.fst (D : Measure (FullData X))) := by
  let μ : Measure (FullData X) := D
  have H := condDistrib_compProd_factor_of_indicators (μ := μ) (x := Prod.fst)
    (t := tx) (y := ypair) measurable_fst measurable_snd.fst measurable_snd.snd ?_
  · simpa only [tx, ypair, Prod.eta, Measure.map_id'] using H
  · intro A B hA hB
    have H := hU A B hB
    refine (condExp_congr_ae (Filter.Eventually.of_forall ?_)).trans H
    intro w
    by_cases hw : w.2.1 ∈ A <;> by_cases hy : w.2.2 ∈ B <;>
      simp [Set.indicator, Set.mem_prod, hw, hy, tx, ypair]

theorem dr_propensity_kernel (D : Study X) :
    propensityAtX D =ᵐ[(D : Measure (FullData X))] fun w =>
      (condDistrib tx Prod.fst (D : Measure (FullData X)) w.1).real {true} := by
  have H := condDistrib_ae_eq_condExp (μ := (D : Measure (FullData X))) (X := Prod.fst)
    (Y := tx) measurable_fst measurable_snd.fst (measurableSet_singleton true)
  exact (condExp_congr_ae (Filter.Eventually.of_forall (fun w => by
    cases h : w.2.1 <;> simp [tInd, tx, h, Set.indicator]))).trans H.symm

abbrev outArm (b : Bool) (z : ℝ × ℝ) : ℝ := if b then z.2 else z.1

theorem dr_outcome_kernel (D : Study X) (hY : OutcomesInUnit D) (hU : Unconfounded D) :
    outcomeRegAtXT D =ᵐ[(D : Measure (FullData X))] fun w =>
      ∫ z, outArm w.2.1 z ∂condDistrib ypair Prod.fst (D : Measure (FullData X)) w.1 := by
  let μ : Measure (FullData X) := D
  let f : (X × Bool) × (ℝ × ℝ) → ℝ := fun v => outArm v.1.2 v.2
  have ht : Measurable (txpart (X := X)) := measurable_fst.prodMk measurable_snd.fst
  have hy : Measurable (ypair (X := X)) := measurable_snd.snd
  have hf : Measurable f := by
    apply Measurable.ite ((measurableSet_singleton true).preimage measurable_fst.snd)
      (by fun_prop) (by fun_prop)
  have hi : Integrable (fun w => f (txpart w, ypair w)) μ := by
    refine Integrable.of_bound (hf.comp (ht.prodMk hy)).aestronglyMeasurable 1 ?_
    filter_upwards [hY] with w hw
    have H : outArm w.2.1 w.2.2 ∈ Icc (0 : ℝ) 1 := by
      cases w.2.1 <;> simp [outArm, hw.1, hw.2]
    simpa [f, outArm, txpart, ypair, Real.norm_eq_abs, abs_of_nonneg H.1] using H.2
  have hd : μ.map (fun w : FullData X => (w.1, tx w, ypair w)) =
      (μ.map Prod.fst) ⊗ₘ (condDistrib tx Prod.fst μ ×ₖ condDistrib ypair Prod.fst μ) := by
    simpa only [tx, ypair, Prod.eta, Measure.map_id'] using dr_joint_factor D hU
  have hK := ae_of_ae_map ht.aemeasurable
    (condDistrib_ae_of_factored_law (μ := μ) (x := Prod.fst) (t := tx) (y := ypair)
      measurable_fst measurable_snd.fst hy hd)
  have hce := condExp_prod_ae_eq_integral_condDistrib ht hy.aemeasurable hf.stronglyMeasurable hi
  refine hce.trans ?_
  filter_upwards [hK] with w hw
  change (∫ z, outArm w.2.1 z ∂condDistrib ypair txpart μ (txpart w)) =
    ∫ z, outArm w.2.1 z ∂condDistrib ypair Prod.fst μ w.1
  rw [hw, Kernel.comap_apply]

noncomputable abbrev kernelArmMean (D : Study X) (b : Bool) (x : X) : ℝ :=
  ∫ z, outArm b z ∂condDistrib ypair Prod.fst (D : Measure (FullData X)) x

theorem dr_arm_masses (D : Study X) (c : ℝ) (hc : 0 < c) (hO : Overlap c D) :
    ∀ᵐ x ∂((D : Measure (FullData X)).map Prod.fst),
      ∀ b : Bool, condDistrib tx Prod.fst (D : Measure (FullData X)) x {b} ≠ 0 := by
  let μ : Measure (FullData X) := D
  let k := condDistrib tx Prod.fst μ
  have hr := dr_propensity_kernel D
  have hm : Measurable (fun x => (k x).real {true}) :=
    (Kernel.measurable_coe k (measurableSet_singleton true)).ennreal_toReal
  have hpos : ∀ᵐ x ∂(μ.map Prod.fst), c ≤ (k x).real {true} ∧ (k x).real {true} ≤ 1 - c := by
    apply (ae_map_iff measurable_fst.aemeasurable ((measurableSet_le measurable_const hm).inter
      (measurableSet_le hm measurable_const))).mpr
    filter_upwards [hO, hr] with w hw hw'
    change c ≤ propensityAtX D w ∧ propensityAtX D w ≤ 1 - c at hw
    rwa [hw'] at hw
  filter_upwards [hpos] with x hx b
  have htrue : 0 < (k x).real {true} := hc.trans_le hx.1
  have hf : ({true} : Set Bool)ᶜ = {false} := by ext b; cases b <;> simp
  have hfalse : 0 < (k x).real {false} := by
    rw [← hf, measureReal_compl (measurableSet_singleton true), probReal_univ]
    linarith [hx.2]
  cases b
  · intro hn
    change k x {false} = 0 at hn
    simp [measureReal_def, hn] at hfalse
  · intro hn
    change k x {true} = 0 at hn
    simp [measureReal_def, hn] at htrue

theorem dr_realized_arm (D : Study X) (c : ℝ) (hc : 0 < c)
    (hY : OutcomesInUnit D) (hU : Unconfounded D) (hO : Overlap c D)
    (p m0 m1 : X → ℝ) (hR : Realizes D p m0 m1) :
    ∀ᵐ x ∂((D : Measure (FullData X)).map Prod.fst),
      m0 x = kernelArmMean D false x ∧ m1 x = kernelArmMean D true x := by
  let μ : Measure (FullData X) := D
  let k := condDistrib tx Prod.fst μ
  let l := condDistrib ypair Prod.fst μ
  have hK : μ = (μ.map Prod.fst) ⊗ₘ (k ×ₖ l) := dr_joint_factor D hU
  have hA : ∀ᵐ w ∂μ, (if w.2.1 then m1 w.1 else m0 w.1) = kernelArmMean D w.2.1 w.1 :=
    Filter.EventuallyEq.trans hR.2 (dr_outcome_kernel D hY hU)
  rw [hK] at hA
  have hpos := dr_arm_masses D c hc hO
  have hArm (b : Bool) :
      ∀ᵐ x ∂(μ.map Prod.fst), (if b then m1 x else m0 x) = kernelArmMean D b x := by
    apply ae_of_compProd_ae_of_positive (κ := k ×ₖ l) (s := ({b} : Set Bool) ×ˢ (univ : Set (ℝ × ℝ)))
    · filter_upwards [hpos] with x hx
      simpa only [Kernel.prod_apply_prod, measure_univ, mul_one] using hx b
    · filter_upwards [hA] with w hw hmem
      have hb : w.2.1 = b := by simpa using hmem.1
      rwa [hb] at hw
  simpa using (hArm false).and (hArm true)

end MinimaxATE.Learnability


open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace MinimaxATE.Learnability

variable {X : Type*} [MeasurableSpace X]

theorem dr_outcome_support (D : Study X) (hY : OutcomesInUnit D) :
    ∀ᵐ x ∂((D : Measure (FullData X)).map Prod.fst),
      ∀ᵐ z ∂condDistrib ypair Prod.fst (D : Measure (FullData X)) x,
        z.1 ∈ Icc (0 : ℝ) 1 ∧ z.2 ∈ Icc (0 : ℝ) 1 := by
  let μ : Measure (FullData X) := D
  have he : (μ.map Prod.fst) ⊗ₘ condDistrib ypair Prod.fst μ =
      μ.map (fun w : FullData X => (w.1, ypair w)) := compProd_map_condDistrib (μ := μ) (Y := ypair) (X := Prod.fst) measurable_snd.snd.aemeasurable
  refine Measure.ae_ae_of_ae_compProd (μ := μ.map Prod.fst) (κ := condDistrib ypair Prod.fst μ)
    (p := fun w => w.2.1 ∈ Icc (0 : ℝ) 1 ∧ w.2.2 ∈ Icc (0 : ℝ) 1) ?_
  rw [he]
  refine (ae_map_iff (measurable_fst.prodMk measurable_snd.snd).aemeasurable ?_).mpr hY
  exact (measurableSet_Icc.preimage measurable_snd.fst).inter
    (measurableSet_Icc.preimage measurable_snd.snd)

private theorem DRSharperBias_dr_integral_bool {Z : Type*} [MeasurableSpace Z]
    (k : Measure Bool) (l : Measure Z) [IsProbabilityMeasure k] [IsFiniteMeasure l]
    (f : Bool × Z → ℝ) (hf : Integrable f (k.prod l)) :
    (∫ bz, f bz ∂k.prod l) =
      k.real {true} * (∫ z, f (true,z) ∂l) + (1 - k.real {true}) * (∫ z, f (false,z) ∂l) := by
  have hc : ({true} : Set Bool)ᶜ = {false} := by ext b; cases b <;> simp
  rw [integral_prod f hf, integral_fintype hf.integral_prod_left, Fintype.univ_bool]
  have hc' : k.real {false} = 1 - k.real {true} := by
    rw [← hc, measureReal_compl (measurableSet_singleton true), probReal_univ]
  rw [Finset.sum_insert (by decide : true ∉ ({false} : Finset Bool)), Finset.sum_singleton]
  simp only [smul_eq_mul, hc']

private theorem DRSharperBias_dr_arm_integrability (l : Measure (ℝ × ℝ)) [IsFiniteMeasure l]
    (h : ∀ᵐ z ∂l, z.1 ∈ Icc (0 : ℝ) 1 ∧ z.2 ∈ Icc (0 : ℝ) 1) :
    Integrable Prod.fst l ∧ Integrable Prod.snd l := by
  constructor
  · refine Integrable.of_bound measurable_fst.aestronglyMeasurable 1 ?_
    filter_upwards [h] with z hz
    simpa [Real.norm_eq_abs, abs_of_nonneg hz.1.1] using hz.1.2
  · refine Integrable.of_bound measurable_snd.aestronglyMeasurable 1 ?_
    filter_upwards [h] with z hz
    simpa [Real.norm_eq_abs, abs_of_nonneg hz.2.1] using hz.2.2

private theorem dr_integral_score {x : X} (k : Measure Bool) (l : Measure (ℝ × ℝ))
    [IsProbabilityMeasure k] [IsProbabilityMeasure l]
    (q a b : X → ℝ)
    (hy : ∀ᵐ z ∂l, z.1 ∈ Icc (0 : ℝ) 1 ∧ z.2 ∈ Icc (0 : ℝ) 1)
    (hi : Integrable (fun z : Bool × ℝ × ℝ => drScore q a b (observe (x,z))) (k.prod l)) :
    (∫ z : Bool × ℝ × ℝ, drScore q a b (observe (x,z)) ∂k.prod l) =
      populationDR (k.real {true}) (∫ z, z.1 ∂l) (∫ z, z.2 ∂l) (q x) (a x) (b x) := by
  obtain ⟨hl, hr⟩ := DRSharperBias_dr_arm_integrability l hy
  rw [DRSharperBias_dr_integral_bool k l _ hi]
  have hTrue (z : ℝ × ℝ) : drScore q a b (observe (x, true, z)) =
      (b x - a x) + (z.2 - b x) / q x := by simp [drScore, observe, yObs]
  have hFalse (z : ℝ × ℝ) : drScore q a b (observe (x, false, z)) =
      (b x - a x) - (z.1 - a x) / (1 - q x) := by simp [drScore, observe, yObs]
  simp_rw [hTrue, hFalse]
  have hr' : Integrable (fun z : ℝ × ℝ => z.2 - b x) l := hr.sub (integrable_const _)
  have hl' : Integrable (fun z : ℝ × ℝ => z.1 - a x) l := hl.sub (integrable_const _)
  rw [integral_add (f := fun _ => b x - a x) (integrable_const _) (hr'.div_const _),
      integral_sub (f := fun _ => b x - a x) (integrable_const _) (hl'.div_const _)]
  rw [integral_div, integral_div]
  rw [integral_sub (f := fun z : ℝ × ℝ => z.2) (g := fun _ => b x) hr (integrable_const _),
      integral_sub (f := fun z : ℝ × ℝ => z.1) (g := fun _ => a x) hl (integrable_const _)]
  simp only [integral_const, probReal_univ, one_smul]
  unfold populationDR
  ring

theorem dr_score_integrable (D : Study X) (c : ℝ) (hc : 0 < c)
    (hY : OutcomesInUnit D) (q a b : X → ℝ)
    (hq : Measurable q) (ha : Measurable a) (hb : Measurable b)
    (hqr : ∀ x, q x ∈ Icc c (1-c)) (har : ∀ x, a x ∈ Icc (0 : ℝ) 1)
    (hbr : ∀ x, b x ∈ Icc (0 : ℝ) 1) :
    Integrable (fun w => drScore q a b (observe w)) (D : Measure (FullData X)) := by
  have ht : Measurable (tInd (X := X)) := Measurable.ite
    ((measurableSet_singleton true).preimage measurable_snd.fst) measurable_const measurable_const
  have hy : Measurable (yObs (X := X)) := Measurable.ite
    ((measurableSet_singleton true).preimage measurable_snd.fst) measurable_snd.snd.snd measurable_snd.snd.fst
  have meas : Measurable (fun w : FullData X => drScore q a b (observe w)) := by
    change Measurable (fun w : FullData X =>
      b w.1 - a w.1 + tInd w * (yObs w - b w.1) / q w.1 -
      (1 - tInd w) * (yObs w - a w.1) / (1 - q w.1))
    have hq' := hq.comp (measurable_fst : Measurable (Prod.fst : FullData X → X))
    have ha' := ha.comp (measurable_fst : Measurable (Prod.fst : FullData X → X))
    have hb' := hb.comp (measurable_fst : Measurable (Prod.fst : FullData X → X))
    fun_prop
  refine Integrable.of_bound meas.aestronglyMeasurable (1 + 1 / c) ?_
  filter_upwards [hY] with w hw
  have hdiff : ∀ u v : ℝ, u ∈ Icc (0 : ℝ) 1 → v ∈ Icc (0 : ℝ) 1 → |u - v| ≤ 1 :=
    fun u v hu hv => abs_le.mpr ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩
  have hD := hdiff _ _ (hbr w.1) (har w.1)
  have he (d z m : ℝ) (hd : c ≤ d) (hz : z ∈ Icc (0 : ℝ) 1) (hm : m ∈ Icc (0 : ℝ) 1) :
      |(z-m)/d| ≤ 1/c := by
    rw [abs_div, abs_of_pos (hc.trans_le hd)]
    exact (div_le_div_of_nonneg_right (hdiff z m hz hm) (hc.le.trans hd)).trans
      (div_le_div_of_nonneg_left zero_le_one hc hd)
  rw [Real.norm_eq_abs]
  have hqc : c ≤ 1 - q w.1 := by linarith [(hqr w.1).2]
  cases h : w.2.1
  · have hh := he (1 - q w.1) w.2.2.1 (a w.1) hqc hw.1 (har w.1)
    simp only [drScore, observe, yObs, h, Bool.false_eq_true, if_false, zero_mul,
      zero_div, add_zero, sub_zero, one_mul]
    exact (abs_sub _ _).trans (add_le_add hD hh)
  · have hh := he (q w.1) w.2.2.2 (b w.1) (hqr w.1).1 hw.2 (hbr w.1)
    simp only [drScore, observe, yObs, h, if_true, one_mul, sub_self, zero_mul, zero_div, sub_zero]
    exact (abs_add_le ..).trans (add_le_add hD hh)

theorem dr_expected_score_kernel (D : Study X) (hY : OutcomesInUnit D) (hU : Unconfounded D)
    (q a b : X → ℝ) (hI : Integrable (fun w => drScore q a b (observe w)) (D : Measure (FullData X))) :
    (∫ w, drScore q a b (observe w) ∂(D : Measure (FullData X))) =
      ∫ x, populationDR ((condDistrib tx Prod.fst (D : Measure (FullData X)) x).real {true})
        (kernelArmMean D false x) (kernelArmMean D true x) (q x) (a x) (b x)
        ∂((D : Measure (FullData X)).map Prod.fst) := by
  let μ : Measure (FullData X) := D
  let k := condDistrib tx Prod.fst μ
  let l := condDistrib ypair Prod.fst μ
  let f : FullData X → ℝ := fun w => drScore q a b (observe w)
  have H : μ = (μ.map Prod.fst) ⊗ₘ (k ×ₖ l) := dr_joint_factor D hU
  have hf : Integrable f ((μ.map Prod.fst) ⊗ₘ (k ×ₖ l)) := H ▸ hI
  change (∫ w, f w ∂μ) = _
  conv_lhs => rw [H, Measure.integral_compProd hf]
  have hsections := ((Measure.integrable_compProd_iff hf.1).mp hf).1
  apply integral_congr_ae
  filter_upwards [dr_outcome_support D hY, hsections] with x hx hfx
  rw [Kernel.prod_apply] at hfx ⊢
  exact dr_integral_score (k x) (l x) q a b hx hfx

theorem dr_ate_kernel (D : Study X) (hY : OutcomesInUnit D) :
    ate D = ∫ w, (kernelArmMean D true w.1 - kernelArmMean D false w.1)
      ∂(D : Measure (FullData X)) := by
  let μ : Measure (FullData X) := D
  let f : ℝ × ℝ → ℝ := fun z => z.2 - z.1
  have hf : Measurable f := measurable_snd.sub measurable_fst
  have hI : Integrable (fun w : FullData X => f (ypair w)) μ := by
    refine Integrable.of_bound (hf.comp measurable_snd.snd).aestronglyMeasurable 1 ?_
    filter_upwards [hY] with w hw
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hw.1.2, hw.2.1], by linarith [hw.1.1, hw.2.2]⟩
  have hc := condExp_ae_eq_integral_condDistrib (μ := μ) (X := Prod.fst) (Y := ypair)
    measurable_fst measurable_snd.snd.aemeasurable hf.stronglyMeasurable hI
  calc
    ate D = ∫ w, condExp (sigmaX X) μ (fun w => f (ypair w)) w ∂μ :=
      (integral_condExp (hm := measurable_fst.comap_le)).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hc, ae_of_ae_map measurable_fst.aemeasurable (dr_outcome_support D hY)]
        with w hw hy
      obtain ⟨h0,h1⟩ := DRSharperBias_dr_arm_integrability
        (condDistrib ypair Prod.fst μ w.1) hy
      rw [hw]
      exact integral_sub (f := fun z : ℝ × ℝ => z.2) (g := fun z => z.1) h1 h0

theorem dr_kernel_mean_measurable (D : Study X) (b : Bool) : Measurable (kernelArmMean D b) := by
  have hf : StronglyMeasurable (outArm b) := by
    cases b
    · exact measurable_fst.stronglyMeasurable
    · exact measurable_snd.stronglyMeasurable
  exact ((hf.comp_measurable measurable_snd).integral_condDistrib (μ := (D : Measure (FullData X))) (Y := ypair) (X := Prod.fst)).measurable

theorem dr_kernel_mean_range (D : Study X) (hY : OutcomesInUnit D) (b : Bool) :
    ∀ᵐ w ∂(D : Measure (FullData X)), kernelArmMean D b w.1 ∈ Icc (0 : ℝ) 1 := by
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable (dr_outcome_support D hY)] with w hw
  obtain ⟨h0,h1⟩ := DRSharperBias_dr_arm_integrability _ hw
  have hb : ∀ᵐ z ∂condDistrib ypair Prod.fst (D : Measure (FullData X)) w.1,
      outArm b z ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [hw] with z hz
    cases b <;> simp [outArm, hz.1, hz.2]
  have hi : Integrable (outArm b) (condDistrib ypair Prod.fst (D : Measure (FullData X)) w.1) := by
    cases b
    · exact h0
    · exact h1
  refine ⟨integral_nonneg_of_ae (hb.mono fun _ hz => hz.1), ?_⟩
  simpa only [integral_const, probReal_univ, one_smul] using
    (integral_mono_ae hi (integrable_const (1 : ℝ)) (hb.mono fun _ hz => hz.2))

end MinimaxATE.Learnability

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
open MeasureTheory
namespace MinimaxATE.Learnability

/-- Under two-sided overlap, the worst combined inverse-propensity weight is
at an endpoint. This retains the smaller weight on the smaller error. -/
theorem inverse_overlap_sharp_bound (c q e₁ e₀ : ℝ)
    (hc : 0 < c) (hqc : c ≤ q) (hcq : q ≤ 1 - c) (he₁ : 0 ≤ e₁) (he₀ : 0 ≤ e₀) :
    e₁ / q + e₀ / (1 - q) ≤ max e₁ e₀ / c + min e₁ e₀ / (1 - c) := by
  have hqp : 0 < q := hc.trans_le hqc
  have hq1 : 0 < 1 - q := by linarith
  have hc1 : 0 < 1 - c := by linarith
  have hden : 0 < c * (1 - c) := mul_pos hc hc1
  have hprod : c * (1 - c) ≤ q * (1 - q) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hqc) (sub_nonneg.mpr hcq)]
  have heA : e₁ / q ≤ (1 - q) * e₁ / (c * (1 - c)) := by
    apply (div_le_div_iff₀ hqp hden).mpr
    nlinarith [mul_le_mul_of_nonneg_left hprod he₁]
  have heB : e₀ / (1 - q) ≤ q * e₀ / (c * (1 - c)) := by
    apply (div_le_div_iff₀ hq1 hden).mpr
    nlinarith [mul_le_mul_of_nonneg_left hprod he₀]
  apply (add_le_add heA heB).trans
  rw [← add_div]
  have hweight : (1 - q) * e₁ + q * e₀ ≤ (1 - c) * max e₁ e₀ + c * min e₁ e₀ := by
    rcases le_total e₀ e₁ with h | h
    · rw [max_eq_left h, min_eq_right h]
      nlinarith [mul_nonneg (sub_nonneg.mpr hqc) (sub_nonneg.mpr h)]
    · rw [max_eq_right h, min_eq_left h]
      nlinarith [mul_nonneg (sub_nonneg.mpr hcq) (sub_nonneg.mpr h)]
  refine (div_le_div_of_nonneg_right hweight hden.le).trans_eq ?_
  field_simp

/-- The uniform combined inverse-weight bound is attained at one of the two ends of the interval. -/
theorem inverse_overlap_sharp_attained (c e₁ e₀ : ℝ) (hc : c ≤ 1 - c) :
    ∃ q ∈ Set.Icc c (1 - c),
      e₁ / q + e₀ / (1 - q) = max e₁ e₀ / c + min e₁ e₀ / (1 - c) := by
  rcases le_total e₀ e₁ with h | h
  · exact ⟨c, ⟨le_rfl, hc⟩, by rw [max_eq_left h, min_eq_right h]⟩
  · refine ⟨1 - c, ⟨hc, le_rfl⟩, ?_⟩
    rw [max_eq_right h, min_eq_left h, sub_sub_cancel]
    exact add_comm ..

theorem dr_pointwise_sharp_bound (p m0 m1 q a b c : ℝ) (hc : 0 < c)
    (hqc : c ≤ q) (hcq : q ≤ 1 - c) :
    |populationDR p m0 m1 q a b - (m1 - m0)| ≤
      |p - q| * (max |m1 - b| |m0 - a| / c + min |m1 - b| |m0 - a| / (1 - c)) := by
  have hp0 : 0 < q := hc.trans_le hqc
  have hp1 : 0 < 1 - q := by linarith
  rw [dr_algebra _ _ _ _ _ _ hp0.ne' hp1.ne', abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (abs_add_le ..).trans
  rw [abs_div, abs_div, abs_of_pos hp0, abs_of_pos hp1]
  exact inverse_overlap_sharp_bound _ _ _ _ hc hqc hcq (abs_nonneg _) (abs_nonneg _)

/-- The expected DR bias can put the larger weight only on the larger arm error. -/
theorem dr_integral_sharp_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (p m0 m1 q a b : Ω → ℝ) (c : ℝ) (hc : 0 < c)
    (hq : ∀ᵐ w ∂μ, c ≤ q w ∧ q w ≤ 1 - c)
    (h0 : Integrable (fun w => |p w - q w| * |m0 w - a w|) μ)
    (h1 : Integrable (fun w => |p w - q w| * |m1 w - b w|) μ)
    (hD : Integrable (fun w => populationDR (p w) (m0 w) (m1 w) (q w) (a w) (b w)) μ)
    (hA : Integrable (fun w => m1 w - m0 w) μ) :
    |(∫ w, populationDR (p w) (m0 w) (m1 w) (q w) (a w) (b w) ∂μ)
        - ∫ w, (m1 w - m0 w) ∂μ| ≤
      (∫ w, max (|p w - q w| * |m1 w - b w|) (|p w - q w| * |m0 w - a w|) ∂μ) / c +
      (∫ w, min (|p w - q w| * |m1 w - b w|) (|p w - q w| * |m0 w - a w|) ∂μ) / (1 - c) := by
  let e1 : Ω → ℝ := fun w => |p w - q w| * |m1 w - b w|
  let e0 : Ω → ℝ := fun w => |p w - q w| * |m0 w - a w|
  let f : Ω → ℝ := fun w => populationDR (p w) (m0 w) (m1 w) (q w) (a w) (b w) - (m1 w - m0 w)
  have hi : Integrable (fun w => max (e1 w) (e0 w) / c + min (e1 w) (e0 w) / (1-c)) μ :=
    ((h1.sup h0).div_const _).add ((h1.inf h0).div_const _)
  rw [← integral_sub hD hA]
  calc
    |∫ w, f w ∂μ| ≤ ∫ w, |f w| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ w, max (e1 w) (e0 w) / c + min (e1 w) (e0 w) / (1-c) ∂μ := by
      apply integral_mono_ae (hD.sub hA).abs hi
      filter_upwards [hq] with w hw
      have hh := dr_pointwise_sharp_bound (p w) (m0 w) (m1 w) (q w) (a w) (b w) c hc hw.1 hw.2
      change |f w| ≤ _
      convert hh using 1
      simp only [e1, e0, ← mul_max_of_nonneg _ _ (abs_nonneg (p w - q w)),
        ← mul_min_of_nonneg _ _ (abs_nonneg (p w - q w)), mul_add, ← mul_div_assoc]
    _ = _ := by
      have hmax : Integrable (fun w => max (e1 w) (e0 w) / c) μ := (h1.sup h0).div_const c
      have hmin : Integrable (fun w => min (e1 w) (e0 w) / (1 - c)) μ := (h1.inf h0).div_const (1-c)
      rw [integral_add hmax hmin, integral_div, integral_div]

end MinimaxATE.Learnability

namespace MinimaxATE.Learnability

theorem dr_bias_sharp {X : Type*} [MeasurableSpace X] (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1 / 2)
    (D : Study X) (hY : OutcomesInUnit D) (hU : Unconfounded D) (hO : Overlap c D)
    (p m₀ m₁ : X → ℝ) (hR : Realizes D p m₀ m₁)
    (pH m₀H m₁H : X → ℝ) (hpH : Measurable pH) (hm₀H : Measurable m₀H) (hm₁H : Measurable m₁H)
    (hpHr : ∀ x, pH x ∈ Set.Icc c (1 - c)) (hm₀Hr : ∀ x, m₀H x ∈ Set.Icc (0 : ℝ) 1)
    (hm₁Hr : ∀ x, m₁H x ∈ Set.Icc (0 : ℝ) 1) :
    (∫ ω, drScore pH m₀H m₁H (observe ω) ∂(D : Measure (FullData X))) - ate D =
        ∫ ω, (p ω.1 - pH ω.1) *
            ((m₁ ω.1 - m₁H ω.1) / pH ω.1 + (m₀ ω.1 - m₀H ω.1) / (1 - pH ω.1))
          ∂(D : Measure (FullData X)) ∧
      |(∫ ω, drScore pH m₀H m₁H (observe ω) ∂(D : Measure (FullData X))) - ate D| ≤
        (∫ ω, max (|p ω.1 - pH ω.1| * |m₁ ω.1 - m₁H ω.1|)
          (|p ω.1 - pH ω.1| * |m₀ ω.1 - m₀H ω.1|) ∂(D : Measure (FullData X))) / c +
        (∫ ω, min (|p ω.1 - pH ω.1| * |m₁ ω.1 - m₁H ω.1|)
          (|p ω.1 - pH ω.1| * |m₀ ω.1 - m₀H ω.1|) ∂(D : Measure (FullData X))) / (1 - c) := by

  let μ : Measure (FullData X) := D
  let pk : X → ℝ := fun x => (condDistrib tx Prod.fst μ x).real {true}
  let l0 := kernelArmMean D false
  let l1 := kernelArmMean D true
  let PP : FullData X → ℝ := fun w => p w.1
  let M0 : FullData X → ℝ := fun w => m₀ w.1
  let M1 : FullData X → ℝ := fun w => m₁ w.1
  let Q : FullData X → ℝ := fun w => pH w.1
  let A : FullData X → ℝ := fun w => m₀H w.1
  let B : FullData X → ℝ := fun w => m₁H w.1
  have hpv : PP =ᵐ[μ] fun w => pk w.1 :=
    Filter.EventuallyEq.trans hR.1 (dr_propensity_kernel D)
  have hmv := ae_of_ae_map measurable_fst.aemeasurable
    (dr_realized_arm D c hc0 hY hU hO p m₀ m₁ hR)
  have hm0v : M0 =ᵐ[μ] fun w => l0 w.1 := hmv.mono fun _ hw => hw.1
  have hm1v : M1 =ᵐ[μ] fun w => l1 w.1 := hmv.mono fun _ hw => hw.2
  have hpk : Measurable pk := (Kernel.measurable_coe _ (measurableSet_singleton true)).ennreal_toReal
  have hl0 : Measurable l0 := dr_kernel_mean_measurable D false
  have hl1 : Measurable l1 := dr_kernel_mean_measurable D true
  have hsm (f : X → ℝ) (hf : Measurable f) :
      AEStronglyMeasurable (fun w : FullData X => f w.1) μ := (hf.comp measurable_fst).aestronglyMeasurable
  have hpam := (hsm pk hpk).congr hpv.symm
  have hm0am := (hsm l0 hl0).congr hm0v.symm
  have hm1am := (hsm l1 hl1).congr hm1v.symm
  have hqam : AEStronglyMeasurable Q μ := hsm pH hpH
  have haam : AEStronglyMeasurable A μ := hsm m₀H hm₀H
  have hbam : AEStronglyMeasurable B μ := hsm m₁H hm₁H
  have hpr : ∀ᵐ w ∂μ, PP w ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [hO, hR.1] with w hw he
    change c ≤ propensityAtX D w ∧ propensityAtX D w ≤ 1 - c at hw
    change p w.1 = propensityAtX D w at he
    change p w.1 ∈ Icc (0 : ℝ) 1
    rw [he]
    exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have hm0r : ∀ᵐ w ∂μ, M0 w ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [hm0v, dr_kernel_mean_range D hY false] with w he hw
    rwa [he]
  have hm1r : ∀ᵐ w ∂μ, M1 w ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [hm1v, dr_kernel_mean_range D hY true] with w he hw
    rwa [he]
  have hqr : ∀ w, Q w ∈ Icc (0 : ℝ) 1 :=
    fun w => ⟨by linarith [(hpHr w.1).1], by linarith [(hpHr w.1).2]⟩
  have hdiff : ∀ u v : ℝ, u ∈ Icc (0 : ℝ) 1 → v ∈ Icc (0 : ℝ) 1 → |u - v| ≤ 1 :=
    fun u v hu hv => abs_le.mpr ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩
  have hErr (M N : FullData X → ℝ) (hm : AEStronglyMeasurable M μ) (hn : AEStronglyMeasurable N μ)
      (hmr : ∀ᵐ w ∂μ, M w ∈ Icc (0 : ℝ) 1) (hnr : ∀ w, N w ∈ Icc (0 : ℝ) 1) :
      Integrable (fun w => |PP w - Q w| * |M w - N w|) μ := by
    have hpa : AEMeasurable (fun w => |PP w - Q w|) μ :=
      continuous_abs.measurable.comp_aemeasurable (hpam.aemeasurable.sub hqam.aemeasurable)
    have hma : AEMeasurable (fun w => |M w - N w|) μ :=
      continuous_abs.measurable.comp_aemeasurable (hm.aemeasurable.sub hn.aemeasurable)
    exact Integrable.of_bound (hpa.mul hma).aestronglyMeasurable 1 (by
      filter_upwards [hpr, hmr] with w hp hm
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
      exact mul_le_one₀ (hdiff _ _ hp (hqr w)) (abs_nonneg _) (hdiff _ _ hm (hnr w)))
  have h0 := hErr M0 A hm0am haam hm0r (fun w => hm₀Hr w.1)
  have h1 := hErr M1 B hm1am hbam hm1r (fun w => hm₁Hr w.1)
  have hAint : Integrable (fun w => M1 w - M0 w) μ := by
    refine Integrable.of_bound (hm1am.sub hm0am) 1 ?_
    filter_upwards [hm0r, hm1r] with w hw0 hw1
    rw [Real.norm_eq_abs]
    exact hdiff _ _ hw1 hw0
  have hDint : Integrable (fun w => populationDR (PP w) (M0 w) (M1 w) (Q w) (A w) (B w)) μ := by
    have hmeas : AEStronglyMeasurable
        (fun w => populationDR (PP w) (M0 w) (M1 w) (Q w) (A w) (B w)) μ := by
      apply AEMeasurable.aestronglyMeasurable
      unfold populationDR
      exact ((hbam.aemeasurable.sub haam.aemeasurable).add
        ((hpam.aemeasurable.mul (hm1am.aemeasurable.sub hbam.aemeasurable)).div hqam.aemeasurable)).sub
          (((aemeasurable_const.sub hpam.aemeasurable).mul
            (hm0am.aemeasurable.sub haam.aemeasurable)).div (aemeasurable_const.sub hqam.aemeasurable))
    refine Integrable.of_bound hmeas (1 + 1 / c + 1 / c) ?_
    filter_upwards [hpr, hm0r, hm1r] with w hwp hwm0 hwm1
    have hq1 : c ≤ 1 - Q w := by linarith [(hpHr w.1).2]
    have hterm (v u m d : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1)
        (hm : m ∈ Icc (0 : ℝ) 1) (hd : c ≤ d) : |v * (u-m)/d| ≤ 1/c := by
      rw [abs_div, abs_of_pos (hc0.trans_le hd), abs_mul, abs_of_nonneg hv.1]
      exact (div_le_div_of_nonneg_right
        (mul_le_one₀ hv.2 (abs_nonneg _) (hdiff _ _ hu hm)) (hc0.le.trans hd)).trans
        (div_le_div_of_nonneg_left zero_le_one hc0 hd)
    rw [Real.norm_eq_abs, populationDR]
    apply (abs_sub _ _).trans
    apply add_le_add
    · exact (abs_add_le ..).trans (add_le_add (hdiff _ _ (hm₁Hr w.1) (hm₀Hr w.1))
        (hterm _ _ _ _ hwp hwm1 (hm₁Hr w.1) (hpHr w.1).1))
    · exact hterm _ _ _ _ ⟨by linarith [hwp.2], by linarith [hwp.1]⟩ hwm0 (hm₀Hr w.1) hq1
  have hFit : ∀ᵐ w ∂μ, c ≤ Q w ∧ c ≤ 1 - Q w :=
    Filter.Eventually.of_forall fun w => ⟨(hpHr w.1).1, by linarith [(hpHr w.1).2]⟩
  have hS : (∫ w, drScore pH m₀H m₁H (observe w) ∂μ) =
      ∫ w, populationDR (PP w) (M0 w) (M1 w) (Q w) (A w) (B w) ∂μ := by
    rw [dr_expected_score_kernel D hY hU pH m₀H m₁H
      (dr_score_integrable D c hc0 hY pH m₀H m₁H hpH hm₀H hm₁H hpHr hm₀Hr hm₁Hr)]
    have hM : Measurable (fun x => populationDR (pk x) (l0 x) (l1 x) (pH x) (m₀H x) (m₁H x)) := by
      unfold populationDR
      fun_prop
    rw [integral_map measurable_fst.aemeasurable hM.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [hpv, hm0v, hm1v] with w hw hw0 hw1
    change populationDR (pk w.1) (l0 w.1) (l1 w.1) (Q w) (A w) (B w) = _
    rw [hw, hw0, hw1]
  have hT : ate D = ∫ w, (M1 w - M0 w) ∂μ := by
    rw [dr_ate_kernel D hY]
    apply integral_congr_ae
    filter_upwards [hm0v, hm1v] with w hw0 hw1
    change l1 w.1 - l0 w.1 = M1 w - M0 w
    rw [hw0, hw1]
  change ((∫ w, drScore pH m₀H m₁H (observe w) ∂μ) - ate D = _) ∧ _
  rw [hS, hT]
  constructor
  · rw [← integral_sub hDint hAint]
    apply integral_congr_ae
    filter_upwards [hFit] with w hw
    exact dr_algebra _ _ _ _ _ _ (hc0.trans_le hw.1).ne' (hc0.trans_le hw.2).ne'
  · have hFit' : ∀ᵐ w ∂μ, c ≤ Q w ∧ Q w ≤ 1 - c :=
      Filter.Eventually.of_forall fun w => hpHr w.1
    exact dr_integral_sharp_bound PP M0 M1 Q A B c hc0 hFit' h0 h1 hDint hAint

end MinimaxATE.Learnability
end HiddenProofPart0

section HiddenProofPart1
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal BigOperators
namespace MinimaxATE.Learnability

private instance : IsProbabilityMeasure fairCoin := by
  unfold fairCoin
  infer_instance

noncomputable def heldOutScore {O : Type*} (g : O → ℝ) (v : O × Bool) : ℝ :=
  if v.2 then 0 else 2 * g v.1

theorem heldOutScore_measurable {O : Type*} [MeasurableSpace O] {g : O → ℝ}
    (hg : Measurable g) : Measurable (heldOutScore g) :=
  Measurable.ite ((measurableSet_singleton true).preimage measurable_snd)
    measurable_const (measurable_const.mul (hg.comp measurable_fst))

theorem heldOutScore_integral {O : Type*} [MeasurableSpace O] {ν : Measure O}
    [IsProbabilityMeasure ν] {g : O → ℝ} (hg : Integrable g ν) :
    (∫ v, heldOutScore g v ∂ν.prod fairCoin) = ∫ x, g x ∂ν := by
  have H (x : O) : (∫ b, heldOutScore g (x,b) ∂fairCoin) = g x := by
    rw [integral_fintype (Integrable.of_finite), Fintype.univ_bool]
    simp [heldOutScore, fairCoin, measureReal_def, PMF.toMeasure_apply_singleton _ _
      (measurableSet_singleton _), PMF.uniformOfFintype_apply, smul_eq_mul]
  have he : heldOutScore g =
      (fun v => g v.1 * (if v.2 then (0:ℝ) else 2)) := by
    funext v
    rcases v with ⟨x,b⟩
    cases b <;> simp [heldOutScore,mul_comm]
  have hi : Integrable (heldOutScore g) (ν.prod fairCoin) := by
    rw [he]
    exact hg.mul_prod (show Integrable (fun b : Bool => if b then (0:ℝ) else 2) fairCoin from Integrable.of_finite)
  rw [integral_prod _ hi]
  simp_rw [H]

theorem heldOutScore_range {O : Type*} [MeasurableSpace O] {ν : Measure O}
    [IsProbabilityMeasure ν] {g : O → ℝ} (hg : Measurable g) {K : ℝ} (hK : 0 ≤ K)
    (hr : ∀ᵐ x ∂ν, g x ∈ Icc (-K) K) :
    ∀ᵐ v ∂ν.prod fairCoin, heldOutScore g v ∈ Icc (-(2*K)) (2*K) := by
  apply (Measure.ae_prod_iff_ae_ae
    (measurableSet_Icc.preimage (heldOutScore_measurable hg))).mpr
  filter_upwards [hr] with x hx
  refine Eventually.of_forall fun b => ?_
  cases b
  · change 2 * g x ∈ Icc (-(2*K)) (2*K)
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · simp [heldOutScore, hK]

theorem subg_abs_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {g : Ω → ℝ} {K : ℝ≥0}
    (hg : HasSubgaussianMGF g K μ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {x | t ≤ |g x|} ≤ 2 * Real.exp (-t^2 / (2 * K)) := by
  have hsub : {x | t ≤ |g x|} ⊆ {x | t ≤ g x} ∪ {x | t ≤ -g x} := by
    intro x hx
    by_cases h : 0 ≤ g x
    · exact Or.inl (by simpa only [mem_setOf_eq, abs_of_nonneg h] using hx)
    · exact Or.inr (by simpa only [mem_setOf_eq, abs_of_neg (lt_of_not_ge h)] using hx)
  calc
    _ ≤ μ.real ({x | t ≤ g x} ∪ {x | t ≤ -g x}) := measureReal_mono hsub
    _ ≤ μ.real {x | t ≤ g x} + μ.real {x | t ≤ -g x} := measureReal_union_le _ _
    _ ≤ _ := by
      have h := add_le_add (hg.measure_ge_le ht) (hg.neg.measure_ge_le ht)
      simpa only [Pi.neg_apply, two_mul] using h

/-- Two-sided concentration for fixed scores evaluated in a fair random holdout,
without conditioning on the size of the held-out sample. -/
theorem heldOutScore_paired_tail {O : Type*} [MeasurableSpace O] {ν : Measure O}
    [IsProbabilityMeasure ν] {g : O → ℝ} (hg : Measurable g)
    {K : ℝ} (hK : 0 < K) (hr : ∀ᵐ x ∂ν, g x ∈ Icc (-K) K)
    {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) :
    let μ := Measure.pi (fun _ : Fin n => ν.prod fairCoin)
    μ.real {v | t ≤ |(2 / (n:ℝ)) * (∑ i, if (v i).2 then 0 else g (v i).1) - ∫ x, g x ∂ν|}
      ≤ 2 * Real.exp (-(n:ℝ) * t^2 / (8 * K^2)) := by
  dsimp only
  let k := ν.prod fairCoin
  let μ := Measure.pi (fun _ : Fin n => k)
  let c : ℝ≥0 := (‖(2*K) - (-(2*K))‖₊ / 2)^2
  let f : O × Bool → ℝ := fun w => heldOutScore g w - ∫ x, g x ∂ν
  have hI : Integrable g ν := Integrable.of_mem_Icc _ _ hg.aemeasurable hr
  have hF : HasSubgaussianMGF f c k := by
    have H := hasSubgaussianMGF_of_mem_Icc (heldOutScore_measurable hg).aemeasurable
      (heldOutScore_range hg hK.le hr)
    rwa [heldOutScore_integral hI] at H
  have hindep : iIndepFun (fun (i : Fin n) (v : Fin n → O × Bool) => f (v i)) μ :=
    iIndepFun_pi (fun _ => hF.aemeasurable)
  have hcoord (i : Fin n) : HasSubgaussianMGF (fun v : Fin n → O × Bool => f (v i)) c μ := by
    have hmp := measurePreserving_eval (μ := fun _ : Fin n => k) i
    exact HasSubgaussianMGF.of_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hF)
  have hsum : HasSubgaussianMGF (fun v : Fin n → O × Bool => ∑ i, f (v i))
      ((n : ℝ≥0) * c) μ := by
    convert HasSubgaussianMGF.sum_of_iIndepFun hindep (s := Finset.univ)
      (c := fun _ => c) (fun i _ => hcoord i) using 1
    simp
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hc : (c : ℝ) = 4*K^2 := by
    dsimp [c]
    rw [abs_of_nonneg (by linarith)]
    norm_num
    ring
  have habs := subg_abs_tail hsum (mul_nonneg hnR.le ht)
  have hEvent : {v : Fin n → O × Bool | t ≤ |(2 / (n:ℝ)) * (∑ i, if (v i).2 then 0 else g (v i).1) - ∫ x, g x ∂ν|}
       = {v | (n:ℝ)*t ≤ |∑ i, f (v i)|} := by
    ext v
    simp only [Set.mem_ofPred_eq]
    have hsum' : (∑ i : Fin n, f (v i)) =
        (n:ℝ) * ((2 / (n:ℝ)) * (∑ i, if (v i).2 then 0 else g (v i).1) - ∫ x, g x ∂ν) := by
      simp only [f, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, heldOutScore]
      have he (i : Fin n) : (if (v i).2 then (0:ℝ) else 2 * g (v i).1) =
          2 * (if (v i).2 then 0 else g (v i).1) := by
        cases h : (v i).2 <;> simp [h]
      simp_rw [he, ← Finset.mul_sum]
      field_simp
    rw [hsum', abs_mul, abs_of_pos hnR]
    exact (mul_le_mul_iff_right₀ hnR).symm
  rw [hEvent]
  have hexp : -(↑n * t) ^ 2 / (2 * ↑((n : ℝ≥0)*c)) =
      -(n:ℝ) * t^2 / (8 * K^2) := by
    push_cast
    rw [hc]
    field_simp [hnR.ne', hK.ne']
    <;> ring
  simpa only [hexp] using habs

theorem heldOutScore_tail {O : Type*} [MeasurableSpace O] {ν : Measure O}
    [IsProbabilityMeasure ν] {g : O → ℝ} (hg : Measurable g)
    {K : ℝ} (hK : 0 < K) (hr : ∀ᵐ x ∂ν, g x ∈ Icc (-K) K)
    {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) :
    let μ := (Measure.pi (fun _ : Fin n => ν)).prod (Measure.pi fun _ : Fin n => fairCoin)
    μ.real {w | t ≤ |(2 / (n:ℝ)) * (∑ i, if w.2 i then 0 else g (w.1 i)) - ∫ x, g x ∂ν|}
      ≤ 2 * Real.exp (-(n:ℝ) * t^2 / (8 * K^2)) := by
  dsimp only
  let e := MeasurableEquiv.arrowProdEquivProdArrow O Bool (Fin n)
  have he := measurePreserving_arrowProdEquivProdArrow O Bool (Fin n)
    (fun _ => ν) (fun _ => fairCoin)
  rw [← he.map_eq]
  have hms : MeasurableSet {w : (Fin n → O) × (Fin n → Bool) | t ≤
      |(2 / (n:ℝ)) * (∑ i, if w.2 i then 0 else g (w.1 i)) - ∫ x, g x ∂ν|} := by
    have H (i : Fin n) : Measurable (fun w : (Fin n → O) × (Fin n → Bool) =>
        if w.2 i then (0:ℝ) else g (w.1 i)) :=
      Measurable.ite ((measurableSet_singleton true).preimage
        ((measurable_pi_apply i).comp measurable_snd)) measurable_const
        (hg.comp ((measurable_pi_apply i).comp measurable_fst))
    exact measurableSet_le measurable_const
      (continuous_abs.measurable.comp
        ((measurable_const.mul (Finset.measurable_sum _ fun i _ => H i)).sub_const _))
  rw [measureReal_def, Measure.map_apply he.measurable hms]
  exact heldOutScore_paired_tail hg hK hr hn ht

theorem drScore_measurable_fixed {X : Type*} [MeasurableSpace X] {q a b : X → ℝ}
    (hq : Measurable q) (ha : Measurable a) (hb : Measurable b) :
    Measurable (drScore q a b) := by
  have ht : Measurable (fun z : Obs X => if z.2.1 then (1:ℝ) else 0) :=
    Measurable.ite ((measurableSet_singleton true).preimage measurable_snd.fst)
      measurable_const measurable_const
  have hq' := hq.comp (measurable_fst : Measurable (Prod.fst : Obs X → X))
  have ha' := ha.comp (measurable_fst : Measurable (Prod.fst : Obs X → X))
  have hb' := hb.comp (measurable_fst : Measurable (Prod.fst : Obs X → X))
  unfold drScore
  fun_prop

theorem drScore_fixed_range {X : Type*} (q a b : X → ℝ)
    {c : ℝ} (hc : 0 < c) (z : Obs X)
    (hq : q z.1 ∈ Icc c (1-c)) (ha : a z.1 ∈ Icc (0:ℝ) 1) (hb : b z.1 ∈ Icc (0:ℝ) 1)
    (hy : z.2.2 ∈ Icc (0:ℝ) 1) :
    drScore q a b z ∈ Icc (-(1/c)) (1/c) := by
  have Hq : 0 < q z.1 := hc.trans_le hq.1
  have H1q : 0 < 1 - q z.1 := by linarith [hq.2]
  have Hc1 : c ≤ 1 - q z.1 := by linarith [hq.2]
  have hmix : (1 - q z.1) * b z.1 + q z.1 * a z.1 ∈ Icc (0:ℝ) 1 := by
    constructor
    · exact add_nonneg (mul_nonneg H1q.le hb.1) (mul_nonneg Hq.le ha.1)
    · nlinarith [mul_le_mul_of_nonneg_left hb.2 H1q.le, mul_le_mul_of_nonneg_left ha.2 Hq.le]
  cases h : z.2.1
  · have hh : drScore q a b z = ((1 - q z.1) * b z.1 + q z.1 * a z.1 - z.2.2) / (1 - q z.1) := by
      simp only [drScore, h, Bool.false_eq_true, if_false, zero_mul, zero_div, add_zero, sub_zero, one_mul]
      field_simp
      ring
    rw [hh]
    have hu := div_le_div_of_nonneg_left (show 0 ≤ (1:ℝ) by norm_num) hc Hc1
    have hs : |((1 - q z.1) * b z.1 + q z.1 * a z.1 - z.2.2) / (1 - q z.1)|
        ≤ 1 / (1 - q z.1) := by
      rw [abs_div, abs_of_pos H1q]
      apply div_le_div_of_nonneg_right _ H1q.le
      exact abs_le.mpr ⟨by linarith [hmix.1, hy.2], by linarith [hmix.2, hy.1]⟩
    exact abs_le.mp (hs.trans hu)
  · have hh : drScore q a b z = (z.2.2 - ((1 - q z.1) * b z.1 + q z.1 * a z.1)) / q z.1 := by
      simp only [drScore, h, if_true, one_mul, sub_self, zero_mul, zero_div, sub_zero]
      field_simp
      ring
    rw [hh]
    have hu := div_le_div_of_nonneg_left (show 0 ≤ (1:ℝ) by norm_num) hc hq.1
    have hs : |(z.2.2 - ((1 - q z.1) * b z.1 + q z.1 * a z.1)) / q z.1| ≤ 1 / q z.1 := by
      rw [abs_div, abs_of_pos Hq]
      apply div_le_div_of_nonneg_right _ Hq.le
      exact abs_le.mpr ⟨by linarith [hy.1, hmix.2], by linarith [hy.2, hmix.1]⟩
    exact abs_le.mp (hs.trans hu)

private theorem observed_measurable_fixed {X : Type*} [MeasurableSpace X] :
    Measurable (observe (X := X)) :=
  measurable_fst.prodMk (measurable_snd.fst.prodMk
    (Measurable.ite ((measurableSet_singleton true).preimage measurable_snd.fst)
      measurable_snd.snd.snd measurable_snd.snd.fst))

private theorem observed_in_unit_fixed {X : Type*} [MeasurableSpace X]
    (D : Study X) (hY : OutcomesInUnit D) :
    ∀ᵐ z ∂observedLaw D, z.2.2 ∈ Icc (0:ℝ) 1 := by
  apply (ae_map_iff observed_measurable_fixed.aemeasurable
    (measurableSet_Icc.preimage measurable_snd.snd)).mpr
  filter_upwards [hY] with w hw
  change yObs w ∈ Icc (0:ℝ) 1
  cases h : w.2.1
  · simpa only [yObs, h, Bool.false_eq_true, if_false] using hw.1
  · simpa only [yObs, h, if_true] using hw.2

private theorem clip_success (a b : ℝ) (hb : b ∈ Icc (-1:ℝ) 1) :
    |clipUnit a - b| ≤ |a - b| := by
  have H : clipUnit b = b := by rw [clipUnit, min_eq_right hb.2, max_eq_right hb.1]
  conv_lhs => rw [← H]
  unfold clipUnit
  rw [max_comm (-1), max_comm (-1)]
  exact (abs_max_sub_max_le_abs _ _ _).trans (by simpa using abs_min_sub_min_le_max 1 a 1 b)

private theorem ate_in_unit_fixed {X : Type*} [MeasurableSpace X] (D : Study X)
    (hY : OutcomesInUnit D) : ate D ∈ Icc (-1:ℝ) 1 := by
  let f : FullData X → ℝ := fun w => w.2.2.2 - w.2.2.1
  have he : ∀ᵐ w ∂(D : Measure (FullData X)), f w ∈ Icc (-1:ℝ) 1 := by
    filter_upwards [hY] with w hw
    exact ⟨by dsimp [f]; linarith [hw.1.2, hw.2.1],
      by dsimp [f]; linarith [hw.1.1, hw.2.2]⟩
  change (∫ w, f w ∂(D : Measure (FullData X))) ∈ Icc (-1:ℝ) 1
  have hI : Integrable f (D : Measure (FullData X)) := Integrable.of_mem_Icc _ _
    (measurable_snd.snd.snd.sub measurable_snd.snd.fst).aemeasurable he
  constructor
  · simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono_ae (integrable_const (-1:ℝ)) hI (he.mono fun _ hw => hw.1)
  · simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono_ae hI (integrable_const (1:ℝ)) (he.mono fun _ hw => hw.2)

/-- Finite-sample guarantee for a single set of fixed nuisance functions, with
no reuse of the held-out data in the fit. Unlike the published bound with
log(1/δ), the corrected log(2/δ) controls the two-sided error for every δ. -/
theorem dr_fixedFits_confidence {X : Type*} [MeasurableSpace X] (c : ℝ) (hc : 0 < c)
    (hc1 : c < 1 / 2) (D : Study X) (hY : OutcomesInUnit D) (hU : Unconfounded D)
    (hO : Overlap c D) (p m0 m1 q a b : X → ℝ) (hR : Realizes D p m0 m1)
    (hq : Measurable q) (ha : Measurable a) (hb : Measurable b)
    (hqr : ∀ x, q x ∈ Icc c (1-c)) (har : ∀ x, a x ∈ Icc (0:ℝ) 1)
    (hbr : ∀ x, b x ∈ Icc (0:ℝ) 1)
    {n : ℕ} (hn : 0 < n) (part : (Fin n → X) → Finpartition (Finset.univ : Finset (Fin n)))
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    let μ : Measure (FullData X) := D
    let B :=
      (∫ w, max (|p w.1-q w.1| * |m1 w.1-b w.1|) (|p w.1-q w.1| * |m0 w.1-a w.1|) ∂μ) / c +
      (∫ w, min (|p w.1-q w.1| * |m1 w.1-b w.1|) (|p w.1-q w.1| * |m0 w.1-a w.1|) ∂μ) / (1-c)
    (splitSampleLaw D n).real {w |
      B + Real.sqrt (8 * (1/c)^2 * Real.log (2/δ) / n) ≤
        |aipwPartition (part (fun i => (w.1 i).1)) (fun _ => q) (fun _ => a) (fun _ => b) w.1 w.2 - ate D|}
      ≤ δ := by
  dsimp only
  let μ : Measure (FullData X) := D
  let ν := observedLaw D
  let g := drScore q a b
  let B :=
    (∫ w, max (|p w.1-q w.1| * |m1 w.1-b w.1|) (|p w.1-q w.1| * |m0 w.1-a w.1|) ∂μ) / c +
    (∫ w, min (|p w.1-q w.1| * |m1 w.1-b w.1|) (|p w.1-q w.1| * |m0 w.1-a w.1|) ∂μ) / (1-c)
  let t := Real.sqrt (8 * (1/c)^2 * Real.log (2/δ) / n)
  let raw (w : (Fin n → Obs X) × (Fin n → Bool)) :=
    (2 / (n:ℝ)) * (∑ i, if w.2 i then 0 else g (w.1 i))
  have hg := drScore_measurable_fixed hq ha hb
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map observed_measurable_fixed.aemeasurable
  haveI : IsProbabilityMeasure (splitSampleLaw D n) := by unfold splitSampleLaw; infer_instance
  have hgr : ∀ᵐ z ∂ν, g z ∈ Icc (-(1/c)) (1/c) := by
    filter_upwards [observed_in_unit_fixed D hY] with z hz
    exact drScore_fixed_range q a b hc z (hqr _) (har _) (hbr _) hz
  have h1c : 0 < 1/c := by positivity
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have hBias : |(∫ x, g x ∂ν) - ate D| ≤ B := by
    have H := (dr_bias_sharp c hc hc1 D hY hU hO p m0 m1 hR q a b hq ha hb hqr har hbr).2
    change |(∫ x, g x ∂μ.map observe) - ate D| ≤ B
    rwa [integral_map observed_measurable_fixed.aemeasurable hg.aestronglyMeasurable]
  have hsub : {w | B + t ≤
      |aipwPartition (part (fun i => (w.1 i).1)) (fun _ => q) (fun _ => a) (fun _ => b) w.1 w.2 - ate D|}
      ⊆ {w | t ≤ |raw w - ∫ x, g x ∂ν|} := by
    intro w hw
    change B + t ≤ |clipUnit (raw w) - ate D| at hw
    change t ≤ |raw w - ∫ x, g x ∂ν|
    have hc' := clip_success (raw w) (ate D) (ate_in_unit_fixed D hY)
    have htr := abs_sub_le (raw w) (∫ x, g x ∂ν) (ate D)
    linarith
  have htail := heldOutScore_tail hg h1c hgr hn ht
  change (splitSampleLaw D n).real {w | t ≤ |raw w - ∫ x, g x ∂ν|}
    ≤ 2 * Real.exp (-(n:ℝ) * t^2 / (8 * (1/c)^2)) at htail
  refine (measureReal_mono hsub).trans (htail.trans_eq ?_)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hL : 0 ≤ Real.log (2/δ) := Real.log_nonneg (by
    apply (le_div_iff₀ hδ).mpr
    linarith)
  have he : -(n:ℝ) * t^2 / (8 * (1/c)^2) = -Real.log (2/δ) := by
    dsimp [t]
    rw [Real.sq_sqrt (by positivity)]
    field_simp [hnR.ne', hc.ne']
  rw [he, Real.exp_neg, Real.exp_log (by positivity)]
  field_simp

/-- There is no need to discard a random half of an independent validation set. -/
theorem fullValidation_tail {O : Type*} [MeasurableSpace O] {ν : Measure O}
    [IsProbabilityMeasure ν] {g : O → ℝ} (hg : Measurable g)
    {K : ℝ} (hK : 0 < K) (hr : ∀ᵐ x ∂ν, g x ∈ Icc (-K) K)
    {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) :
    let μ := Measure.pi (fun _ : Fin n => ν)
    μ.real {v | t ≤ |(∑ i, g (v i)) / (n:ℝ) - ∫ x, g x ∂ν|}
      ≤ 2 * Real.exp (-(n:ℝ) * t^2 / (2 * K^2)) := by
  dsimp only
  let μ := Measure.pi (fun _ : Fin n => ν)
  let c : ℝ≥0 := (‖ K - (-K) ‖₊ / 2)^2
  let f : O → ℝ := fun w => g w - ∫ x, g x ∂ν
  have hF : HasSubgaussianMGF f c ν :=
    hasSubgaussianMGF_of_mem_Icc hg.aemeasurable hr
  have hindep : iIndepFun (fun (i : Fin n) (v : Fin n → O) => f (v i)) μ :=
    iIndepFun_pi (fun _ => hF.aemeasurable)
  have hcoord (i : Fin n) : HasSubgaussianMGF (fun v : Fin n → O => f (v i)) c μ := by
    have hmp := measurePreserving_eval (μ := fun _ : Fin n => ν) i
    exact HasSubgaussianMGF.of_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hF)
  have hsum : HasSubgaussianMGF (fun v : Fin n → O => ∑ i, f (v i))
      ((n : ℝ≥0) * c) μ := by
    convert HasSubgaussianMGF.sum_of_iIndepFun hindep (s := Finset.univ)
      (c := fun _ => c) (fun i _ => hcoord i) using 1
    simp
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hc : (c : ℝ) = K^2 := by
    dsimp [c]
    rw [abs_of_nonneg (by linarith)]
    ring
  have habs := subg_abs_tail hsum (mul_nonneg hnR.le ht)
  have hEvent : {v : Fin n → O | t ≤ |(∑ i, g (v i)) / (n:ℝ) - ∫ x, g x ∂ν|}
      = {v | (n:ℝ)*t ≤ |∑ i, f (v i)|} := by
    ext v
    simp only [Set.mem_ofPred_eq]
    have hsum' : (∑ i : Fin n, f (v i)) =
        (n:ℝ) * ((∑ i, g (v i)) / (n:ℝ) - ∫ x, g x ∂ν) := by
      simp only [f, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp
    rw [hsum', abs_mul, abs_of_pos hnR]
    exact (mul_le_mul_iff_right₀ hnR).symm
  rw [hEvent]
  have hexp : -(↑n * t) ^ 2 / (2 * ↑((n : ℝ≥0)*c)) =
      -(n:ℝ) * t^2 / (2 * K^2) := by
    push_cast
    rw [hc]
    field_simp [hnR.ne', hK.ne']
    <;> ring
  simpa only [hexp] using habs

/-- Finite-sample error with externally fitted nuisances and all independent
validation observations. The sampling radius is half that of the split estimator. -/
theorem dr_fullValidation_confidence {X : Type*} [MeasurableSpace X] (c : ℝ) (hc : 0 < c)
    (hc1 : c < 1 / 2) (D : Study X) (hY : OutcomesInUnit D) (hU : Unconfounded D)
    (hO : Overlap c D) (p m0 m1 q a b : X → ℝ) (hR : Realizes D p m0 m1)
    (hq : Measurable q) (ha : Measurable a) (hb : Measurable b)
    (hqr : ∀ x, q x ∈ Icc c (1-c)) (har : ∀ x, a x ∈ Icc (0:ℝ) 1)
    (hbr : ∀ x, b x ∈ Icc (0:ℝ) 1)
    {n : ℕ} (hn : 0 < n)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    let μ : Measure (FullData X) := D
    let B :=
      (∫ w, max (|p w.1-q w.1| * |m1 w.1-b w.1|) (|p w.1-q w.1| * |m0 w.1-a w.1|) ∂μ) / c +
      (∫ w, min (|p w.1-q w.1| * |m1 w.1-b w.1|) (|p w.1-q w.1| * |m0 w.1-a w.1|) ∂μ) / (1-c)
    (Measure.pi (fun _ : Fin n => observedLaw D)).real {w |
      B + Real.sqrt (2 * (1/c)^2 * Real.log (2/δ) / n) ≤
        |clipUnit ((∑ i, drScore q a b (w i)) / (n:ℝ)) - ate D|}
      ≤ δ := by
  dsimp only
  let μ : Measure (FullData X) := D
  let ν := observedLaw D
  let g := drScore q a b
  let B :=
    (∫ w, max (|p w.1-q w.1| * |m1 w.1-b w.1|) (|p w.1-q w.1| * |m0 w.1-a w.1|) ∂μ) / c +
    (∫ w, min (|p w.1-q w.1| * |m1 w.1-b w.1|) (|p w.1-q w.1| * |m0 w.1-a w.1|) ∂μ) / (1-c)
  let t := Real.sqrt (2 * (1/c)^2 * Real.log (2/δ) / n)
  let raw (w : Fin n → Obs X) := (∑ i, g (w i)) / (n:ℝ)
  have hg := drScore_measurable_fixed hq ha hb
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map observed_measurable_fixed.aemeasurable
  haveI : IsProbabilityMeasure (Measure.pi (fun _ : Fin n => ν)) := by infer_instance
  have hgr : ∀ᵐ z ∂ν, g z ∈ Icc (-(1/c)) (1/c) := by
    filter_upwards [observed_in_unit_fixed D hY] with z hz
    exact drScore_fixed_range q a b hc z (hqr _) (har _) (hbr _) hz
  have h1c : 0 < 1/c := by positivity
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have hBias : |(∫ x, g x ∂ν) - ate D| ≤ B := by
    have H := (dr_bias_sharp c hc hc1 D hY hU hO p m0 m1 hR q a b hq ha hb hqr har hbr).2
    change |(∫ x, g x ∂μ.map observe) - ate D| ≤ B
    rwa [integral_map observed_measurable_fixed.aemeasurable hg.aestronglyMeasurable]
  have hsub : {w | B + t ≤
      |clipUnit ((∑ i, drScore q a b (w i)) / (n:ℝ)) - ate D|}
      ⊆ {w | t ≤ |raw w - ∫ x, g x ∂ν|} := by
    intro w hw
    change B + t ≤ |clipUnit (raw w) - ate D| at hw
    change t ≤ |raw w - ∫ x, g x ∂ν|
    have hc' := clip_success (raw w) (ate D) (ate_in_unit_fixed D hY)
    have htr := abs_sub_le (raw w) (∫ x, g x ∂ν) (ate D)
    linarith
  have htail := fullValidation_tail hg h1c hgr hn ht
  change (Measure.pi (fun _ : Fin n => observedLaw D)).real {w | t ≤ |raw w - ∫ x, g x ∂ν|}
    ≤ 2 * Real.exp (-(n:ℝ) * t^2 / (2 * (1/c)^2)) at htail
  refine (measureReal_mono hsub).trans (htail.trans_eq ?_)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hL : 0 ≤ Real.log (2/δ) := Real.log_nonneg (by
    apply (le_div_iff₀ hδ).mpr
    linarith)
  have he : -(n:ℝ) * t^2 / (2 * (1/c)^2) = -Real.log (2/δ) := by
    dsimp [t]
    rw [Real.sq_sqrt (by positivity)]
    field_simp [hnR.ne', hc.ne']
  rw [he, Real.exp_neg, Real.exp_log (by positivity)]
  field_simp

end MinimaxATE.Learnability
end HiddenProofPart1

section HiddenProofPart2
open MeasureTheory ProbabilityTheory Set Filter MeasurableSpace
open scoped ENNReal BigOperators
namespace MinimaxATE.Learnability

variable {ι X Y : Type*} [Fintype ι] [MeasurableSpace X] [MeasurableSpace Y]

/-- Independently draw one conditional response at each fixed coordinate. -/
noncomputable def finiteCoordinateKernel (κ : Kernel X Y) [IsMarkovKernel κ] :
    Kernel (ι → X) (ι → Y) where
  toFun x := Measure.pi fun i => κ (x i)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ ?_
    have hgen : (MeasurableSpace.pi : MeasurableSpace (ι → Y)) =
        generateFrom (Set.pi univ '' Set.pi univ (fun _ : ι => {s : Set Y | MeasurableSet s})) :=
      generateFrom_pi.symm
    refine MeasurableSpace.induction_on_inter
      (C := fun s _ => Measurable (fun x : ι → X => (Measure.pi fun i => κ (x i)) s))
      hgen isPiSystem_pi ?_ ?_ ?_ ?_
    · simp
    · rintro _ ⟨s, hs, rfl⟩
      simp only [Measure.pi_pi]
      exact Finset.measurable_prod _ (fun i _ =>
        (Kernel.measurable_coe κ (hs i (mem_univ i))).comp (measurable_pi_apply i))
    · intro s hs hm
      simp only [measure_compl hs (measure_ne_top _ _), measure_univ]
      exact measurable_const.sub hm
    · intro f hd hf hm
      simp only [measure_iUnion hd hf]
      exact Measurable.ennreal_tsum hm

instance (κ : Kernel X Y) [IsMarkovKernel κ] : IsMarkovKernel (finiteCoordinateKernel (ι := ι) κ) :=
  ⟨fun x => inferInstanceAs (IsProbabilityMeasure (Measure.pi fun i : ι => κ (x i)))⟩

private theorem lintegral_coordinate_mul {μ : Measure X} [IsProbabilityMeasure μ]
    (g : ι → X → ℝ≥0∞) (hg : ∀ i, Measurable (g i)) :
    (∫⁻ x : ι → X, ∏ i, g i (x i) ∂Measure.pi (fun _ : ι => μ)) =
      ∏ i, ∫⁻ x, g i x ∂μ := by
  have H := lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ
    (fun i (x : ι → X) => g i (x i)) (iIndepFun_pi (μ := fun _ : ι => μ) (fun i => (hg i).aemeasurable))
    (fun i => (hg i).comp (measurable_pi_apply i))
  rw [H]
  apply Finset.prod_congr rfl
  intro i hi
  have hp := measurePreserving_eval (μ := fun _ : ι => μ) i
  exact (hp.lintegral_comp (hg i)).trans rfl

/-- Resolving all covariates first and drawing the responses independently
from their coordinatewise conditional laws generates the original IID joint law. -/
theorem finiteCoordinateKernel_joint {μ : Measure X} [IsProbabilityMeasure μ]
    (κ : Kernel X Y) [IsMarkovKernel κ] :
    ((Measure.pi (fun _ : ι => μ)) ⊗ₘ finiteCoordinateKernel κ).map
      (MeasurableEquiv.arrowProdEquivProdArrow X Y ι).symm =
      Measure.pi (fun _ : ι => μ ⊗ₘ κ) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow X Y ι
  let C : Set (Set (X × Y)) := Set.image2 (· ×ˢ ·)
    {s : Set X | MeasurableSet s} {t : Set Y | MeasurableSet t}
  symm
  refine Measure.pi_eq_generateFrom (C := fun _ : ι => C) (fun _ => generateFrom_prod)
    (fun _ => isPiSystem_prod) ?_ ?_
  · intro i
    refine ⟨fun _ => Set.univ, ?_, fun _ => measure_lt_top _ _, ?_⟩
    · exact fun _ => ⟨univ, MeasurableSet.univ, univ, MeasurableSet.univ, univ_prod_univ⟩
    · ext x
      exact ⟨fun _ => mem_univ _, fun _ => mem_iUnion.mpr ⟨0,mem_univ _⟩⟩
  · intro sets hsets
    classical
    have H (i : ι) : ∃ (s : Set X) (t : Set Y),
        MeasurableSet s ∧ MeasurableSet t ∧ s ×ˢ t = sets i := by
      obtain ⟨s,hs,t,ht,h⟩ := hsets i
      exact ⟨s,t,hs,ht,h⟩
    choose s t hs ht heq using H
    have hSets : (fun i => s i ×ˢ t i) = sets := funext heq
    rw [← hSets]
    change (((Measure.pi fun _ : ι => μ) ⊗ₘ finiteCoordinateKernel κ).map e.symm)
      (univ.pi fun i => s i ×ˢ t i) = _
    have hpre : e.symm ⁻¹' (univ.pi fun i => s i ×ˢ t i) =
        (univ.pi s) ×ˢ (univ.pi t) := by
      ext w
      simp only [mem_preimage, mem_univ_pi, mem_prod]
      exact forall_and
    rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi (fun i => (hs i).prod (ht i))),
      hpre, Measure.compProd_apply_prod (MeasurableSet.univ_pi hs) (MeasurableSet.univ_pi ht)]
    have hk (x : ι → X) : (finiteCoordinateKernel κ) x (univ.pi t) = ∏ i, κ (x i) (t i) :=
      Measure.pi_pi (fun i => κ (x i)) t
    simp_rw [hk, Measure.compProd_apply_prod (hs _) (ht _)]
    let g (i : ι) : X → ℝ≥0∞ := (s i).indicator (fun x => κ x (t i))
    have hg (i : ι) : Measurable (g i) := (Kernel.measurable_coe κ (ht i)).indicator (hs i)
    simp_rw [← lintegral_indicator (hs _)]
    rw [← lintegral_indicator (MeasurableSet.univ_pi hs), ← lintegral_coordinate_mul g hg]
    apply lintegral_congr
    intro x
    by_cases Hx : x ∈ univ.pi s
    · rw [indicator_of_mem Hx]
      apply Finset.prod_congr rfl
      intro i hi
      unfold g
      rw [indicator_of_mem (Hx i (mem_univ i))]
    · rw [indicator_of_notMem Hx]
      rw [mem_univ_pi, not_forall] at Hx
      obtain ⟨i,hi⟩ := Hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm

end MinimaxATE.Learnability
end HiddenProofPart2

section HiddenProofPart3
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal BigOperators
namespace MinimaxATE.Learnability

variable {ι Y : Type*} [Fintype ι] [MeasurableSpace Y]
variable (ν : ι → Measure Y) [∀ i, IsProbabilityMeasure (ν i)]

/-- Nonidentically distributed independent responses, after a fit is fixed. -/
theorem conditionalValidation_sum_tail (f : ι → Y → ℝ) (hf : ∀ i, Measurable (f i))
    {K : ℝ} (hK : 0 < K) (hr : ∀ i, ∀ᵐ y ∂ν i, f i y ∈ Icc (-K) K)
    {N : ℕ} (hN : 0 < N) (hn : Fintype.card ι ≤ N) {r : ℝ} (hrp : 0 < r) :
    (Measure.pi ν).real {v | r ≤ |∑ i, (f i (v i) - ∫ y, f i y ∂ν i)|}
      ≤ 2 * Real.exp (-r^2 / (2 * N * K^2)) := by
  let c : ℝ≥0 := (‖ K - (-K) ‖₊ / 2)^2
  let g (i : ι) (w : Y) := f i w - ∫ y, f i y ∂ν i
  have hF (i : ι) : HasSubgaussianMGF (g i) c (ν i) :=
    hasSubgaussianMGF_of_mem_Icc (hf i).aemeasurable (hr i)
  have hindep : iIndepFun (fun (i : ι) (v : ι → Y) => g i (v i)) (Measure.pi ν) :=
    iIndepFun_pi (fun i => (hF i).aemeasurable)
  have hcoord (i : ι) : HasSubgaussianMGF (fun v : ι → Y => g i (v i)) c (Measure.pi ν) := by
    have hmp := measurePreserving_eval (μ := ν) i
    exact HasSubgaussianMGF.of_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hF i)
  have hsum : HasSubgaussianMGF (fun v : ι → Y => ∑ i, g i (v i))
      ((Fintype.card ι : ℝ≥0) * c) (Measure.pi ν) := by
    convert HasSubgaussianMGF.sum_of_iIndepFun hindep (s := Finset.univ)
      (c := fun _ => c) (fun i _ => hcoord i) using 1
    simp
  have hc : (c : ℝ) = K^2 := by
    dsimp [c]
    rw [abs_of_nonneg (by linarith)]
    ring
  by_cases hs : Fintype.card ι = 0
  · haveI : IsEmpty ι := Fintype.card_eq_zero_iff.mp hs
    have E : ({v : ι → Y | r ≤ |∑ i, (f i (v i) - ∫ y, f i y ∂ν i)|} : Set _) = ∅ := by
      ext v
      simp [Finset.univ_eq_empty, not_le.mpr hrp]
    rw [E, measureReal_empty]
    positivity
  · have hsR : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hs
    have hnR : (Fintype.card ι : ℝ) ≤ N := by exact_mod_cast hn
    calc
      _ ≤ 2 * Real.exp (-r^2 / (2 * ↑((Fintype.card ι : ℝ≥0)*c))) :=
        subg_abs_tail hsum hrp.le
      _ ≤ _ := by
        push_cast
        rw [hc]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Real.exp_le_exp.mpr
        rw [neg_div, neg_div, neg_le_neg_iff]
        rw [mul_assoc (2:ℝ) (N:ℝ) (K^2)]
        exact div_le_div_of_nonneg_left (sq_nonneg r)
          (by positivity : 0 < 2 * ((Fintype.card ι : ℝ) * K^2))
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hnR (sq_nonneg K)) (by norm_num))


/-- Fit any measurable bounded score on training data. The validation noise
bound is uniform in the fitted score, so it remains valid after averaging
over that independent training input. -/
theorem conditionalValidation_randomFit {T : Type*} [MeasurableSpace T]
    {τ : Measure T} [IsProbabilityMeasure τ]
    (f : ι → T × Y → ℝ) (hf : ∀ i, Measurable (f i))
    {K : ℝ} (hK : 0 < K) (hr : ∀ (u : T) i, ∀ᵐ y ∂ν i, f i (u,y) ∈ Icc (-K) K)
    {N : ℕ} (hN : 0 < N) (hn : Fintype.card ι ≤ N) {r : ℝ} (hrp : 0 < r) :
    (τ.prod (Measure.pi ν)) {w | r ≤ |∑ i, (f i (w.1,w.2 i) - ∫ y, f i (w.1,y) ∂ν i)|}
      ≤ ENNReal.ofReal (2 * Real.exp (-r^2 / (2 * N * K^2))) := by
  let E : Set (T × (ι → Y)) :=
    {w | r ≤ |∑ i, (f i (w.1,w.2 i) - ∫ y, f i (w.1,y) ∂ν i)|}
  have hE : MeasurableSet E := by
    have hterm (i : ι) : Measurable (fun w : T × (ι → Y) =>
        f i (w.1,w.2 i) - ∫ y, f i (w.1,y) ∂ν i) := by
      have hm := ((hf i).stronglyMeasurable.integral_prod_right' (ν := ν i)).measurable
      exact ((hf i).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))).sub
        (hm.comp measurable_fst)
    exact measurableSet_le measurable_const
      (continuous_abs.measurable.comp (Finset.measurable_sum _ fun i _ => hterm i))
  change (τ.prod (Measure.pi ν)) E ≤ _
  rw [Measure.prod_apply hE]
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal
    (2 * Real.exp (-r^2 / (2 * N * K^2)))) fun u => ?_).trans_eq ?_
  · have H := conditionalValidation_sum_tail ν (fun i y => f i (u,y))
      (fun i => (hf i).comp (measurable_const.prodMk measurable_id)) hK (hr u) hN hn hrp
    change (Measure.pi ν) (Prod.mk u ⁻¹' E) ≤ _
    rw [← ofReal_measureReal (by finiteness : (Measure.pi ν) (Prod.mk u ⁻¹' E) ≠ ⊤)]
    exact ENNReal.ofReal_le_ofReal H
  · simp

/-- A finite collection of independent responses can be split by any fixed
training mask. An arbitrary measurable bounded score fitted on training
responses has uniform concentration around its training-dependent mean
on the remaining indices. -/
theorem conditionalValidation_trainingMask (train : ι → Prop) [DecidablePred train]
    (f : {i // ¬train i} → ({i // train i} → Y) × Y → ℝ)
    (hf : ∀ i, Measurable (f i)) {K : ℝ} (hK : 0 < K)
    (hr : ∀ (u : {i // train i} → Y) (i : {i // ¬train i}),
      ∀ᵐ y ∂ν i.1, f i (u,y) ∈ Icc (-K) K)
    {N : ℕ} (hN : 0 < N) (hn : Fintype.card {i // ¬train i} ≤ N) {r : ℝ} (hrp : 0 < r) :
    (Measure.pi ν) {v | r ≤ |∑ i : {i // ¬train i},
        (f i ((fun j : {i // train i} => v j.1),v i.1) -
          ∫ y, f i ((fun j : {i // train i} => v j.1),y) ∂ν i.1)|}
      ≤ ENNReal.ofReal (2 * Real.exp (-r^2 / (2 * N * K^2))) := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => Y) train
  have he := measurePreserving_piEquivPiSubtypeProd ν train
  let τ := Measure.pi (fun i : {i // train i} => ν i.1)
  let ξ := Measure.pi (fun i : {i // ¬train i} => ν i.1)
  let E : Set (({i // train i} → Y) × ({i // ¬train i} → Y)) :=
    {w | r ≤ |∑ i, (f i (w.1,w.2 i) - ∫ y, f i (w.1,y) ∂ν i.1)|}
  have hE : MeasurableSet E := by
    have hterm (i : {i // ¬train i}) : Measurable (fun w : ({i // train i} → Y) ×
        ({i // ¬train i} → Y) => f i (w.1,w.2 i) - ∫ y, f i (w.1,y) ∂ν i.1) := by
      have hm := ((hf i).stronglyMeasurable.integral_prod_right' (ν := ν i.1)).measurable
      exact ((hf i).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))).sub
        (hm.comp measurable_fst)
    exact measurableSet_le measurable_const
      (continuous_abs.measurable.comp (Finset.measurable_sum _ fun i _ => hterm i))
  have H := conditionalValidation_randomFit (fun i : {i // ¬train i} => ν i.1)
    (τ := τ) f hf hK hr hN hn hrp
  change (Measure.pi ν) (e ⁻¹' E) ≤ _
  rw [← Measure.map_apply e.measurable hE, he.map_eq]
  exact H

theorem conditionalValidation_covariateEvent_measurable {X : Type*} [MeasurableSpace X]
    (κ : Kernel X Y) [IsMarkovKernel κ]
    (train : ι → Prop) [DecidablePred train]
    (f : {i // ¬train i} → (((ι → X) × ({i // train i} → Y)) × Y) → ℝ)
    (hf : ∀ i, Measurable (f i)) (r : ℝ) :
    MeasurableSet {w : (ι → X) × (ι → Y) | r ≤ |∑ i : {i // ¬train i},
        (f i ((w.1,(fun j : {i // train i} => w.2 j.1)),w.2 i.1) -
          ∫ y, f i ((w.1,(fun j : {i // train i} => w.2 j.1)),y) ∂κ (w.1 i.1))|} := by
  let Ω : Type _ := (ι → X) × (ι → Y)
  let U := (ι → X) × ({i // train i} → Y)
  let u : Ω → U := fun w => (w.1,fun j => w.2 j.1)
  have hu : Measurable u :=
    measurable_fst.prodMk (measurable_pi_lambda _ fun j => (measurable_pi_apply j.1).comp measurable_snd)
  let E : Set Ω := {w | r ≤ |∑ i : {i // ¬train i},
    (f i (u w,w.2 i.1) - ∫ y, f i (u w,y) ∂κ (w.1 i.1))|}
  have hE : MeasurableSet E := by
    have H (i : {i // ¬train i}) : Measurable (fun w : Ω => f i (u w,w.2 i.1) -
        ∫ y, f i (u w,y) ∂κ (w.1 i.1)) := by
      have hI : Measurable (fun z : U => z.1 i.1) := (measurable_pi_apply i.1).comp measurable_fst
      have hm := ((hf i).stronglyMeasurable.integral_kernel_prod_right'
        (κ := κ.comap (fun z : U => z.1 i.1) hI)).measurable
      have hm' : Measurable (fun w : Ω => ∫ y, f i (u w,y) ∂κ (w.1 i.1)) := by
        simpa only [Function.comp_def, Kernel.comap_apply, u] using hm.comp hu
      exact ((hf i).comp (hu.prodMk ((measurable_pi_apply i.1).comp measurable_snd))).sub hm'
    exact measurableSet_le measurable_const
      (continuous_abs.measurable.comp (Finset.measurable_sum _ fun i _ => H i))
  exact hE

/-- Unconditional noise bound combining the covariate kernel and the
training/validation partition. Fitting may depend on all covariates and all
training responses, but not held-out responses. -/
theorem conditionalValidation_covariateNoise {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] (κ : Kernel X Y) [IsMarkovKernel κ]
    (train : ι → Prop) [DecidablePred train]
    (f : {i // ¬train i} → (((ι → X) × ({i // train i} → Y)) × Y) → ℝ)
    (hf : ∀ i, Measurable (f i)) {K : ℝ} (hK : 0 < K)
    (hr : ∀ᵐ x ∂Measure.pi (fun _ : ι => μ),
      ∀ (u : {i // train i} → Y) (i : {i // ¬train i}),
        ∀ᵐ y ∂κ (x i.1), f i ((x,u),y) ∈ Icc (-K) K)
    {N : ℕ} (hN : 0 < N) (hn : Fintype.card {i // ¬train i} ≤ N) {r : ℝ} (hrp : 0 < r) :
    let ρ := (Measure.pi (fun _ : ι => μ)) ⊗ₘ finiteCoordinateKernel κ
    ρ {w | r ≤ |∑ i : {i // ¬train i},
        (f i ((w.1,(fun j : {i // train i} => w.2 j.1)),w.2 i.1) -
          ∫ y, f i ((w.1,(fun j : {i // train i} => w.2 j.1)),y) ∂κ (w.1 i.1))|}
      ≤ ENNReal.ofReal (2 * Real.exp (-r^2 / (2 * N * K^2))) := by
  dsimp only
  let μp := Measure.pi (fun _ : ι => μ)
  let ξ := finiteCoordinateKernel (ι := ι) κ
  let Ω := (ι → X) × (ι → Y)
  let U := (ι → X) × ({i // train i} → Y)
  let u : Ω → U := fun w => (w.1,fun j => w.2 j.1)
  have hu : Measurable u :=
    measurable_fst.prodMk (measurable_pi_lambda _ fun j => (measurable_pi_apply j.1).comp measurable_snd)
  let E : Set Ω := {w | r ≤ |∑ i : {i // ¬train i},
    (f i (u w,w.2 i.1) - ∫ y, f i (u w,y) ∂κ (w.1 i.1))|}
  have hE : MeasurableSet E := by
    have H (i : {i // ¬train i}) : Measurable (fun w : Ω => f i (u w,w.2 i.1) -
        ∫ y, f i (u w,y) ∂κ (w.1 i.1)) := by
      have hI : Measurable (fun z : U => z.1 i.1) := (measurable_pi_apply i.1).comp measurable_fst
      have hm := ((hf i).stronglyMeasurable.integral_kernel_prod_right'
        (κ := κ.comap (fun z : U => z.1 i.1) hI)).measurable
      have hm' : Measurable (fun w : Ω => ∫ y, f i (u w,y) ∂κ (w.1 i.1)) := by
        simpa only [Function.comp_def, Kernel.comap_apply, u] using hm.comp hu
      exact ((hf i).comp (hu.prodMk ((measurable_pi_apply i.1).comp measurable_snd))).sub hm'
    exact measurableSet_le measurable_const
      (continuous_abs.measurable.comp (Finset.measurable_sum _ fun i _ => H i))
  change (μp ⊗ₘ ξ) E ≤ _
  rw [Measure.compProd_apply hE]
  have hsec : ∀ᵐ x ∂μp, ξ x (Prod.mk x ⁻¹' E)
      ≤ ENNReal.ofReal (2 * Real.exp (-r^2 / (2 * N * K^2))) := by
    filter_upwards [hr] with x hx
    let g (i : {i // ¬train i}) (w : ({i // train i} → Y) × Y) := f i ((x,w.1),w.2)
    have hg (i : {i // ¬train i}) : Measurable (g i) :=
      (hf i).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    exact conditionalValidation_trainingMask (fun i => κ (x i)) train g hg hK hx hN hn hrp
  exact (lintegral_mono_ae hsec).trans_eq (by simp)

/-- The mask may be drawn independently by any probability law on a
countable set. This retains the conditional noise bound, even though the
score is chosen after seeing the mask, covariates and training responses. -/
theorem conditionalValidation_randomMask {X B : Type*} [MeasurableSpace X]
    [MeasurableSpace B] [MeasurableSingletonClass B] [Countable B]
    {μ : Measure X} [IsProbabilityMeasure μ] {β : Measure B} [IsProbabilityMeasure β]
    (κ : Kernel X Y) [IsMarkovKernel κ] (train : B → ι → Prop) [∀ b, DecidablePred (train b)]
    (f : (b : B) → {i // ¬train b i} → (((ι → X) × ({i // train b i} → Y)) × Y) → ℝ)
    (hf : ∀ b i, Measurable (f b i)) {K : ℝ} (hK : 0 < K)
    (hr : ∀ b, ∀ᵐ x ∂Measure.pi (fun _ : ι => μ),
      ∀ (u : {i // train b i} → Y) (i : {i // ¬train b i}),
        ∀ᵐ y ∂κ (x i.1), f b i ((x,u),y) ∈ Icc (-K) K)
    {N : ℕ} (hN : 0 < N) (hn : ∀ b, Fintype.card {i // ¬train b i} ≤ N) {r : ℝ} (hrp : 0 < r) :
    let ρ := (Measure.pi (fun _ : ι => μ)) ⊗ₘ finiteCoordinateKernel κ
    (ρ.prod β) {z | r ≤ |∑ i : {i // ¬train z.2 i},
        (f z.2 i ((z.1.1,(fun j : {i // train z.2 i} => z.1.2 j.1)),z.1.2 i.1) -
          ∫ y, f z.2 i ((z.1.1,(fun j : {i // train z.2 i} => z.1.2 j.1)),y) ∂κ (z.1.1 i.1))|}
      ≤ ENNReal.ofReal (2 * Real.exp (-r^2 / (2 * N * K^2))) := by
  dsimp only
  let Ω := (ι → X) × (ι → Y)
  let E (b : B) : Set Ω := {w | r ≤ |∑ i : {i // ¬train b i},
    (f b i ((w.1,(fun j : {i // train b i} => w.2 j.1)),w.2 i.1) -
      ∫ y, f b i ((w.1,(fun j : {i // train b i} => w.2 j.1)),y) ∂κ (w.1 i.1))|}
  have hE (b : B) : MeasurableSet (E b) :=
    conditionalValidation_covariateEvent_measurable κ (train b) (f b) (hf b) r
  let A : Set (Ω × B) := {w | w.1 ∈ E w.2}
  have hA : MeasurableSet A := by
    have heq : A = ⋃ b, (E b) ×ˢ ({b} : Set B) := by
      ext w
      simp only [A, mem_ofPred_eq, mem_iUnion, mem_prod, mem_singleton_iff]
      exact ⟨fun h => ⟨w.2,h,rfl⟩, fun ⟨b,hb,he⟩ => he.symm ▸ hb⟩
    rw [heq]
    exact .iUnion fun b => (hE b).prod (measurableSet_singleton b)
  let ρ := (Measure.pi (fun _ : ι => μ)) ⊗ₘ finiteCoordinateKernel κ
  change (ρ.prod β) A ≤ _
  rw [Measure.prod_apply_symm hA]
  have hsec (b : B) : ρ ((fun x => (x,b)) ⁻¹' A) ≤
      ENNReal.ofReal (2 * Real.exp (-r^2 / (2 * N * K^2))) :=
    conditionalValidation_covariateNoise κ (train b) (f b) (hf b) hK (hr b) hN (hn b) hrp
  exact (lintegral_mono hsec).trans_eq (by simp)

end MinimaxATE.Learnability
end HiddenProofPart3

section HiddenProofPart4
open MeasureTheory Set BigOperators
namespace MinimaxATE.Learnability

variable {X : Type*} {n : ℕ}

abbrev TrainResponses (train : Fin n → Bool) := {i // train i = true} → Bool × ℝ × ℝ

/-- Fill held-out responses with fixed placeholders, leaving all covariates
and the actual training observations unchanged. -/
noncomputable def fillTraining (train : Fin n → Bool) (x : Fin n → X)
    (u : TrainResponses train) (i : Fin n) : Obs X :=
  if h : train i = true then observe (x i, u ⟨i,h⟩) else (x i,false,0)

private theorem observe_measurable_nl [MeasurableSpace X] : Measurable (observe (X := X)) :=
  measurable_fst.prodMk (measurable_snd.fst.prodMk
    (Measurable.ite ((measurableSet_singleton true).preimage measurable_snd.fst)
      measurable_snd.snd.snd measurable_snd.snd.fst))

theorem fillTraining_measurable [MeasurableSpace X] (train : Fin n → Bool) :
    Measurable (fun z : (Fin n → X) × TrainResponses train => fillTraining train z.1 z.2) := by
  apply measurable_pi_lambda
  intro i
  by_cases hn : train i = true
  · have H : Measurable (fun z : (Fin n → X) × TrainResponses train =>
        observe (z.1 i, z.2 ⟨i,hn⟩)) :=
      observe_measurable_nl.comp (((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply (⟨i,hn⟩ : {j : Fin n // train j = true})).comp measurable_snd))
    simpa only [fillTraining, dif_pos hn] using H
  · have H : Measurable (fun z : (Fin n → X) × TrainResponses train =>
        (z.1 i,false,(0:ℝ))) :=
      ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_const
    simpa only [fillTraining, dif_neg hn] using H

theorem fillTraining_same_fit
    (q : (Fin n → Obs X) → (Fin n → Bool) → Finset (Fin n) → X → ℝ)
    (h : ∀ z z' : Fin n → Obs X, ∀ b : Fin n → Bool, (∀ i, (z i).1 = (z' i).1) →
        (∀ i, b i = true → z i = z' i) → q z b = q z' b)
    (train : Fin n → Bool) (x : Fin n → X) (v : Fin n → Bool × ℝ × ℝ) :
    q (fillTraining train x (fun j => v j.1)) train =
      q (fun i => observe (x i, v i)) train := by
  refine h _ _ train ?_ ?_
  · intro j
    by_cases hj : train j = true <;> simp [fillTraining,hj,observe]
  · intro j hj
    simp [fillTraining,hj]

theorem fillTraining_part_fit_measurable [MeasurableSpace X]
    (part : (Fin n → X) → Finpartition (Finset.univ : Finset (Fin n)))
    (hpart : ∀ π, MeasurableSet {x : Fin n → X | part x = π})
    (q : (Fin n → Obs X) → (Fin n → Bool) → Finset (Fin n) → X → ℝ)
    (hq : ∀ R : Finset (Fin n),
        Measurable (fun w : ((Fin n → Obs X) × (Fin n → Bool)) × X => q w.1.1 w.1.2 R w.2))
    (train : Fin n → Bool) (i : Fin n) :
    Measurable (fun w : (Fin n → X) × TrainResponses train =>
      q (fillTraining train w.1 w.2) train ((part w.1).part i) (w.1 i)) := by
  classical
  haveI : Finite (Finpartition (Finset.univ : Finset (Fin n))) :=
    Finite.of_injective Finpartition.parts (fun _ _ h => Finpartition.ext h)
  let Ω := (Fin n → X) × TrainResponses train
  let G (π : Finpartition (Finset.univ : Finset (Fin n))) (w : Ω) :=
    q (fillTraining train w.1 w.2) train (π.part i) (w.1 i)
  have hG π : Measurable (G π) := (hq (π.part i)).comp
    (((fillTraining_measurable train).prodMk measurable_const).prodMk ((measurable_pi_apply i).comp measurable_fst))
  intro s hs
  have hEq : (fun w : Ω => G (part w.1) w) ⁻¹' s =
      ⋃ π, {w : Ω | part w.1 = π} ∩ (G π ⁻¹' s) := by
    ext w
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h => ⟨part w.1, rfl,h⟩, fun ⟨π,hπ,h⟩ => hπ ▸ h⟩
  change MeasurableSet ((fun w : Ω => G (part w.1) w) ⁻¹' s)
  rw [hEq]
  exact MeasurableSet.iUnion fun π => ((hpart π).preimage measurable_fst).inter ((hG π) hs)

end MinimaxATE.Learnability
end HiddenProofPart4

section HiddenProofPart5
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal BigOperators
namespace MinimaxATE.Learnability

variable {X : Type*} [MeasurableSpace X] {n : ℕ}

noncomputable def aipwResponseKernel (D : Study X) : Kernel X (Bool × ℝ × ℝ) :=
  condDistrib tx Prod.fst (D : Measure (FullData X)) ×ₖ
    condDistrib ypair Prod.fst (D : Measure (FullData X))
instance (D : Study X) : IsMarkovKernel (aipwResponseKernel D) := by
  unfold aipwResponseKernel
  infer_instance

abbrev FitType (X : Type*) (n : ℕ) :=
  (Fin n → Obs X) → (Fin n → Bool) → Finset (Fin n) → X → ℝ
abbrev PartType (X : Type*) (n : ℕ) :=
  (Fin n → X) → Finpartition (Finset.univ : Finset (Fin n))

noncomputable def exactTrainingScore (part : PartType X n) (q a b : FitType X n)
    (train : Fin n → Bool) (i : Fin n)
    (z : ((Fin n → X) × TrainResponses train) × (Bool × ℝ × ℝ)) : ℝ :=
  let v := fillTraining train z.1.1 z.1.2
  let R := (part z.1.1).part i
  let x := z.1.1 i
  drScore (fun _ => q v train R x) (fun _ => a v train R x) (fun _ => b v train R x)
    (observe (x,z.2))

abbrev FitMeasurable (q : FitType X n) : Prop :=
  ∀ R : Finset (Fin n),
    Measurable (fun w : ((Fin n → Obs X) × (Fin n → Bool)) × X => q w.1.1 w.1.2 R w.2)
abbrev PartMeasurable (part : PartType X n) : Prop :=
  ∀ π, MeasurableSet {x : Fin n → X | part x = π}

theorem exactTrainingScore_measurable (part : PartType X n) (hpart : PartMeasurable part)
    (q a b : FitType X n) (hq : FitMeasurable q) (ha : FitMeasurable a)
    (hb : FitMeasurable b) (train : Fin n → Bool) (i : Fin n) :
    Measurable (exactTrainingScore part q a b train i) := by
  let Ω := ((Fin n → X) × TrainResponses train) × (Bool × ℝ × ℝ)
  let t : Ω → ℝ := fun w => if w.2.1 then 1 else 0
  let y : Ω → ℝ := fun w => if w.2.1 then w.2.2.2 else w.2.2.1
  let scoreFit (f : FitType X n) (z : Ω) :=
    f (fillTraining train z.1.1 z.1.2) train ((part z.1.1).part i) (z.1.1 i)
  have ht : Measurable t :=
    Measurable.ite ((measurableSet_singleton true).preimage measurable_snd.fst)
      measurable_const measurable_const
  have hy : Measurable y :=
    Measurable.ite ((measurableSet_singleton true).preimage measurable_snd.fst)
      measurable_snd.snd.snd measurable_snd.snd.fst
  have hFit (f : FitType X n) (hf : FitMeasurable f) : Measurable (scoreFit f) :=
    (fillTraining_part_fit_measurable part hpart f hf train i).comp measurable_fst
  have hq' := hFit q hq
  have ha' := hFit a ha
  have hb' := hFit b hb
  change Measurable (fun w : Ω => scoreFit b w - scoreFit a w +
    t w * (y w - scoreFit b w) / scoreFit q w -
    (1 - t w) * (y w - scoreFit a w) / (1 - scoreFit q w))
  exact ((hb'.sub ha').add ((ht.mul (hy.sub hb')).div hq')).sub
    (((measurable_const.sub ht).mul (hy.sub ha')).div (measurable_const.sub hq'))

theorem exactAIPW_conditional_noise (D : Study X) (hY : OutcomesInUnit D)
    {c : ℝ} (hc : 0 < c) (part : PartType X n) (hpart : PartMeasurable part)
    (q a b : FitType X n) (hq : FitMeasurable q) (ha : FitMeasurable a) (hb : FitMeasurable b)
    (hR : ∀ z mask R x, q z mask R x ∈ Icc c (1-c) ∧ a z mask R x ∈ Icc (0:ℝ) 1 ∧
      b z mask R x ∈ Icc (0:ℝ) 1)
    (hn : 0 < n) {r : ℝ} (hr : 0 < r) :
    let μ := (D : Measure (FullData X)).map Prod.fst
    let κ := aipwResponseKernel D
    let ρ := (Measure.pi (fun _ : Fin n => μ)) ⊗ₘ finiteCoordinateKernel κ
    let β := Measure.pi (fun _ : Fin n => fairCoin)
    (ρ.prod β) {z | r ≤ |∑ i : {i // ¬z.2 i = true},
        (exactTrainingScore part q a b z.2 i.1 ((z.1.1,fun j => z.1.2 j.1),z.1.2 i.1) -
          ∫ y, exactTrainingScore part q a b z.2 i.1 ((z.1.1,fun j => z.1.2 j.1),y) ∂κ (z.1.1 i.1))|}
      ≤ ENNReal.ofReal (2 * Real.exp (-r^2 / (2 * n * (1/c)^2))) := by
  dsimp only
  let μ := (D : Measure (FullData X)).map Prod.fst
  let κ := aipwResponseKernel D
  haveI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  haveI : IsProbabilityMeasure fairCoin := by unfold fairCoin; infer_instance
  let f (mask : Fin n → Bool) (i : {i // ¬mask i = true}) :=
    exactTrainingScore part q a b mask i.1
  have hf (mask : Fin n → Bool) (i : {i // ¬mask i = true}) : Measurable (f mask i) :=
    exactTrainingScore_measurable part hpart q a b hq ha hb mask i.1
  have hY' : ∀ᵐ x ∂μ, ∀ᵐ w ∂κ x, w.2.1 ∈ Icc (0:ℝ) 1 ∧ w.2.2 ∈ Icc (0:ℝ) 1 := by
    filter_upwards [dr_outcome_support D hY] with x hx
    dsimp only [κ, aipwResponseKernel]
    rw [Kernel.prod_apply]
    apply (Measure.ae_prod_iff_ae_ae
      ((measurableSet_Icc.preimage measurable_snd.fst).inter
       (measurableSet_Icc.preimage measurable_snd.snd))).mpr
    exact Eventually.of_forall fun _ => hx
  have hV : ∀ᵐ x ∂Measure.pi (fun _ : Fin n => μ), ∀ i,
      ∀ᵐ w ∂κ (x i), w.2.1 ∈ Icc (0:ℝ) 1 ∧ w.2.2 ∈ Icc (0:ℝ) 1 := by
    rw [ae_all_iff]
    intro i
    have H := measurePreserving_eval (μ := fun _ : Fin n => μ) i
    exact ae_of_ae_map H.measurable.aemeasurable (H.map_eq.symm ▸ hY')
  have hfR (mask : Fin n → Bool) : ∀ᵐ x ∂Measure.pi (fun _ : Fin n => μ),
      ∀ (u : TrainResponses mask) (i : {i // ¬mask i = true}),
        ∀ᵐ y ∂κ (x i.1), f mask i ((x,u),y) ∈ Icc (-(1/c)) (1/c) := by
    filter_upwards [hV] with x hx u i
    filter_upwards [hx i.1] with y hy
    let z := fillTraining mask x u
    let R := (part x).part i.1
    have hb' := hR z mask R (x i.1)
    change drScore (fun _ => q z mask R (x i.1)) (fun _ => a z mask R (x i.1))
      (fun _ => b z mask R (x i.1)) (observe (x i.1,y)) ∈ Icc (-(1/c)) (1/c)
    refine drScore_fixed_range _ _ _ hc _ hb'.1 hb'.2.1 hb'.2.2 ?_
    cases H : y.1
    · simpa only [observe, yObs, H, Bool.false_eq_true, if_false] using hy.1
    · simpa only [observe, yObs, H, if_true] using hy.2
  exact conditionalValidation_randomMask (μ := μ) (β := Measure.pi (fun _ : Fin n => fairCoin))
    κ (fun mask i => mask i = true) f hf (by positivity : 0 < 1 / c) hfR hn
    (by
      intro mask
      simpa only [Fintype.card_fin] using
        (Fintype.card_le_of_injective (Subtype.val : {i : Fin n // ¬mask i = true} → Fin n)
          Subtype.val_injective)) hr

end MinimaxATE.Learnability
end HiddenProofPart5

section HiddenProofPart6
open Set
open scoped BigOperators
namespace MinimaxATE.Learnability

theorem part_product_error {X : Type*} {n : ℕ} (x : Fin n → X) (R : Finset (Fin n))
    (p ph m mh : X → ℝ) :
    (∑ i ∈ R, |p (x i) - ph (x i)| * |m (x i) - mh (x i)|) ≤
      (R.card : ℝ) * Real.sqrt (partLoss x R ph p) * Real.sqrt (partLoss x R mh m) := by
  by_cases h : R = ∅
  · simp [h]
  have hcard : 0 < (R.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h)
  let a i := ph (x i) - p (x i)
  let b i := mh (x i) - m (x i)
  let A := ∑ i ∈ R, a i ^ 2
  let B := ∑ i ∈ R, b i ^ 2
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hCS : (∑ i ∈ R, |a i| * |b i|) ^ 2 ≤ A * B := by
    have H := Finset.sum_mul_sq_le_sq_mul_sq R (fun i => |a i|) (fun i => |b i|)
    simpa only [sq_abs] using H
  have hroot := Real.le_sqrt_of_sq_le hCS
  rw [Real.sqrt_mul hA] at hroot
  have hnorm : (R.card : ℝ) * Real.sqrt (1 / (R.card : ℝ) * A) *
      Real.sqrt (1 / (R.card : ℝ) * B) = Real.sqrt A * Real.sqrt B := by
    rw [Real.sqrt_mul (by positivity : 0 ≤ 1 / (R.card : ℝ)),
      Real.sqrt_mul (by positivity : 0 ≤ 1 / (R.card : ℝ))]
    calc
      _ = ((R.card : ℝ) * (Real.sqrt (1 / (R.card : ℝ)))^2) * (Real.sqrt A * Real.sqrt B) := by ring
      _ = _ := by
        rw [Real.sq_sqrt (by positivity : 0 ≤ 1 / (R.card : ℝ))]
        field_simp
  have hh : (∑ i ∈ R, |p (x i) - ph (x i)| * |m (x i) - mh (x i)|) =
      (∑ i ∈ R, |a i| * |b i|) := by
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [a,b]
    rw [abs_sub_comm (p (x i)), abs_sub_comm (m (x i))]
  change _ ≤ (R.card : ℝ) * Real.sqrt (1 / (R.card : ℝ) * A) * Real.sqrt (1 / (R.card : ℝ) * B)
  rw [hh, hnorm]
  exact hroot

theorem partition_product_error {X : Type*} {n : ℕ} (x : Fin n → X)
    (part : Finpartition (Finset.univ : Finset (Fin n)))
    (p m : X → ℝ) (ph mh : Finset (Fin n) → X → ℝ) :
    (∑ i, |p (x i) - ph (part.part i) (x i)| * |m (x i) - mh (part.part i) (x i)|) / (n:ℝ) ≤
      ∑ R ∈ part.parts, ((R.card : ℝ) / n) *
        Real.sqrt (partLoss x R (ph R) p) * Real.sqrt (partLoss x R (mh R) m) := by
  classical
  let F (i : Fin n) := |p (x i) - ph (part.part i) (x i)| * |m (x i) - mh (part.part i) (x i)|
  have hsplit : (∑ i, F i) = ∑ R ∈ part.parts, ∑ i ∈ R, F i := by
    conv_lhs => rw [← part.biUnion_parts]
    exact Finset.sum_biUnion (fun R hR S hS hne => part.supIndep.pairwiseDisjoint hR hS hne)
  change (∑ i, F i) / (n:ℝ) ≤ _
  rw [hsplit, Finset.sum_div]
  apply Finset.sum_le_sum
  intro R hR
  have hs : (∑ i ∈ R, F i) = ∑ i ∈ R, |p (x i) - ph R (x i)| * |m (x i) - mh R (x i)| := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [F, part.part_eq_of_mem hR hi]
  rw [hs]
  calc
    _ ≤ ((R.card : ℝ) * Real.sqrt (partLoss x R (ph R) p) *
        Real.sqrt (partLoss x R (mh R) m)) / (n:ℝ) :=
      div_le_div_of_nonneg_right (part_product_error x R p (ph R) m (mh R)) (by positivity)
    _ = _ := by ring

end MinimaxATE.Learnability
end HiddenProofPart6

section HiddenProofPart7
open Set
open scoped BigOperators
namespace MinimaxATE.Learnability

theorem partition_holdout_bias {X : Type*} {n : ℕ} (x : Fin n → X)
    (part : Finpartition (Finset.univ : Finset (Fin n))) (train : Fin n → Bool)
    (p m0 m1 : X → ℝ) (q a b : Finset (Fin n) → X → ℝ)
    {c : ℝ} (hc : 0 < c) (hqr : ∀ i, q (part.part i) (x i) ∈ Icc c (1-c)) :
    |(2 / (n:ℝ)) * (∑ i, if train i then 0 else
        (populationDR (p (x i)) (m0 (x i)) (m1 (x i)) (q (part.part i) (x i))
          (a (part.part i) (x i)) (b (part.part i) (x i)) - (m1 (x i) - m0 (x i))))|
      ≤ (2/c) * (∑ R ∈ part.parts, ((R.card : ℝ)/n) *
        Real.sqrt (partLoss x R (q R) p) *
          (Real.sqrt (partLoss x R (a R) m0) + Real.sqrt (partLoss x R (b R) m1))) := by
  let d (i : Fin n) := populationDR (p (x i)) (m0 (x i)) (m1 (x i)) (q (part.part i) (x i))
      (a (part.part i) (x i)) (b (part.part i) (x i)) - (m1 (x i) - m0 (x i))
  let e (i : Fin n) := |p (x i) - q (part.part i) (x i)|
  let e0 (i : Fin n) := |m0 (x i) - a (part.part i) (x i)|
  let e1 (i : Fin n) := |m1 (x i) - b (part.part i) (x i)|
  have hpt (i : Fin n) : |d i| ≤ (1/c) * (e i * e0 i + e i * e1 i) := by
    let u := q (part.part i) (x i)
    have hq0 : 0 < u := hc.trans_le (hqr i).1
    have hq1 : c ≤ 1 - u := by linarith [(hqr i).2]
    have hq1' : 0 < 1-u := hc.trans_le hq1
    dsimp [d]
    rw [dr_algebra _ _ _ _ _ _ hq0.ne' hq1'.ne', abs_mul]
    change e i * |(m1 (x i) - b (part.part i) (x i)) / u +
        (m0 (x i) - a (part.part i) (x i)) / (1 - u)| ≤ _
    calc
      _ ≤ e i * (e1 i / u + e0 i / (1-u)) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        simpa only [e0,e1,abs_div,abs_of_pos hq0,abs_of_pos hq1'] using
          abs_add_le ((m1 (x i) - b (part.part i) (x i)) / u)
                     ((m0 (x i) - a (part.part i) (x i)) / (1-u))
      _ ≤ e i * (e1 i / c + e0 i / c) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact add_le_add (div_le_div_of_nonneg_left (abs_nonneg _) hc (hqr i).1)
          (div_le_div_of_nonneg_left (abs_nonneg _) hc hq1)
      _ = _ := by ring
  have hh (i : Fin n) : |if train i then (0:ℝ) else d i| ≤ (1/c) * (e i * e0 i + e i * e1 i) := by
    split
    · rw [abs_zero]
      exact (abs_nonneg (d i)).trans (hpt i)
    · exact hpt i
  have hA := partition_product_error x part p m0 q a
  have hB := partition_product_error x part p m1 q b
  change (∑ i, e i * e0 i) / (n:ℝ) ≤ _ at hA
  change (∑ i, e i * e1 i) / (n:ℝ) ≤ _ at hB
  change |(2 / (n:ℝ)) * (∑ i, if train i then 0 else d i)| ≤ _
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2:ℝ) / n)]
  calc
    _ ≤ (2 / (n:ℝ)) * (∑ i, |if train i then (0:ℝ) else d i|) := by
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..) (by positivity)
    _ ≤ (2 / (n:ℝ)) * (∑ i, (1/c) * (e i * e0 i + e i * e1 i)) := by
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hh i) (by positivity)
    _ = (2/c) * ((∑ i, e i * e0 i) / (n:ℝ) + (∑ i, e i * e1 i) / (n:ℝ)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simp_rw [mul_add, Finset.sum_add_distrib]
      exact add_le_add hA hB

end MinimaxATE.Learnability
end HiddenProofPart7

section HiddenProofPart8
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal BigOperators
namespace MinimaxATE.Learnability

variable {X : Type*} [MeasurableSpace X] {n : ℕ}

abbrev Reordered (X : Type*) (n : ℕ) := (Fin n → X) × (Fin n → Bool × ℝ × ℝ)
abbrev EvalState (X : Type*) (n : ℕ) := Reordered X n × (Fin n → Bool)

noncomputable def reorderedLaw (D : Study X) (n : ℕ) : Measure (Reordered X n) :=
  Measure.pi (fun _ : Fin n => (D : Measure (FullData X)).map Prod.fst) ⊗ₘ
    finiteCoordinateKernel (aipwResponseKernel D)
instance (D : Study X) (n : ℕ) : IsProbabilityMeasure (reorderedLaw D n) := by
  haveI : IsProbabilityMeasure ((D : Measure (FullData X)).map Prod.fst) :=
    Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  unfold reorderedLaw
  infer_instance

noncomputable abbrev maskLaw (n : ℕ) := Measure.pi (fun _ : Fin n => fairCoin)
private instance : IsProbabilityMeasure fairCoin := by unfold fairCoin; infer_instance

noncomputable abbrev evalLaw (D : Study X) (n : ℕ) := (reorderedLaw D n).prod (maskLaw n)

def reorderedToObs (w : Reordered X n) : Fin n → Obs X := fun i => observe (w.1 i,w.2 i)

theorem obs_measurable_ate : Measurable (observe (X := X)) :=
  measurable_fst.prodMk (measurable_snd.fst.prodMk
    (Measurable.ite ((measurableSet_singleton true).preimage measurable_snd.fst)
      measurable_snd.snd.snd measurable_snd.snd.fst))

theorem reorderedToObs_measurable : Measurable (@reorderedToObs X n) := by
  apply measurable_pi_lambda
  intro i
  exact obs_measurable_ate.comp (((measurable_pi_apply i).comp measurable_fst).prodMk
    ((measurable_pi_apply i).comp measurable_snd))

theorem evalLaw_map (D : Study X) (hU : Unconfounded D) :
    (evalLaw D n).map (Prod.map (@reorderedToObs X n) id) = splitSampleLaw D n := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow X (Bool × ℝ × ℝ) (Fin n)
  haveI : IsProbabilityMeasure ((D : Measure (FullData X)).map Prod.fst) :=
    Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  have H := finiteCoordinateKernel_joint (ι := Fin n)
    (μ := (D : Measure (FullData X)).map Prod.fst) (aipwResponseKernel D)
  have hj : ((D : Measure (FullData X)).map Prod.fst) ⊗ₘ aipwResponseKernel D =
      (D : Measure (FullData X)) := (dr_joint_factor D hU).symm
  rw [hj] at H
  have hg : Measurable (fun (v : Fin n → FullData X) i => observe (v i)) :=
    measurable_pi_lambda _ fun i => obs_measurable_ate.comp (measurable_pi_apply i)
  have hmap : (reorderedLaw D n).map (@reorderedToObs X n) =
      Measure.pi (fun _ : Fin n => observedLaw D) := by
    change (reorderedLaw D n).map ((fun (v : Fin n → FullData X) i => observe (v i)) ∘ e.symm) = _
    rw [← Measure.map_map hg e.symm.measurable]
    change ((reorderedLaw D n).map e.symm).map _ = _
    rw [show (reorderedLaw D n).map e.symm = Measure.pi (fun _ : Fin n => (D : Measure (FullData X))) from H]
    exact Measure.pi_map_pi (fun _ => obs_measurable_ate.aemeasurable)
  rw [evalLaw, ← Measure.map_prod_map (reorderedLaw D n) (maskLaw n)
    reorderedToObs_measurable measurable_id, hmap, Measure.map_id]
  rfl

theorem evalLaw_fst_covariates (D : Study X) (n : ℕ) :
    (evalLaw D n).map (fun w => (w.1.1,w.2)) =
      (Measure.pi (fun _ : Fin n => (D : Measure (FullData X)).map Prod.fst)).prod (maskLaw n) := by
  haveI : IsProbabilityMeasure ((D : Measure (FullData X)).map Prod.fst) :=
    Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  change (evalLaw D n).map (Prod.map Prod.fst id) = _
  rw [evalLaw, ← Measure.map_prod_map (reorderedLaw D n) (maskLaw n)
    measurable_fst measurable_id, Measure.map_id]
  exact congrArg (fun m : Measure (Fin n → X) => m.prod (maskLaw n)) (Measure.fst_compProd _ _)

end MinimaxATE.Learnability
end HiddenProofPart8

section HiddenProofPart9
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal BigOperators
namespace MinimaxATE.Learnability

variable {X : Type*} [MeasurableSpace X] {n : ℕ}

private theorem DRKernelMeans_dr_integral_bool {Z : Type*} [MeasurableSpace Z]
    (k : Measure Bool) (l : Measure Z) [IsProbabilityMeasure k] [IsFiniteMeasure l]
    (f : Bool × Z → ℝ) (hf : Integrable f (k.prod l)) :
    (∫ bz, f bz ∂k.prod l) =
      k.real {true} * (∫ z, f (true,z) ∂l) + (1 - k.real {true}) * (∫ z, f (false,z) ∂l) := by
  have hc : ({true} : Set Bool)ᶜ = {false} := by ext b; cases b <;> simp
  rw [integral_prod f hf, integral_fintype hf.integral_prod_left, Fintype.univ_bool]
  have hc' : k.real {false} = 1 - k.real {true} := by
    rw [← hc, measureReal_compl (measurableSet_singleton true), probReal_univ]
  rw [Finset.sum_insert (by decide : true ∉ ({false} : Finset Bool)), Finset.sum_singleton]
  simp only [smul_eq_mul, hc']

private theorem DRKernelMeans_dr_arm_integrability (l : Measure (ℝ × ℝ)) [IsFiniteMeasure l]
    (h : ∀ᵐ z ∂l, z.1 ∈ Icc (0 : ℝ) 1 ∧ z.2 ∈ Icc (0 : ℝ) 1) :
    Integrable Prod.fst l ∧ Integrable Prod.snd l := by
  constructor
  · refine Integrable.of_bound measurable_fst.aestronglyMeasurable 1 ?_
    filter_upwards [h] with z hz
    simpa [Real.norm_eq_abs, abs_of_nonneg hz.1.1] using hz.1.2
  · refine Integrable.of_bound measurable_snd.aestronglyMeasurable 1 ?_
    filter_upwards [h] with z hz
    simpa [Real.norm_eq_abs, abs_of_nonneg hz.2.1] using hz.2.2

private theorem eval_dr_integral_score {x : X} (k : Measure Bool) (l : Measure (ℝ × ℝ))
    [IsProbabilityMeasure k] [IsProbabilityMeasure l]
    (q a b : X → ℝ)
    (hy : ∀ᵐ z ∂l, z.1 ∈ Icc (0 : ℝ) 1 ∧ z.2 ∈ Icc (0 : ℝ) 1)
    (hi : Integrable (fun z : Bool × ℝ × ℝ => drScore q a b (observe (x,z))) (k.prod l)) :
    (∫ z : Bool × ℝ × ℝ, drScore q a b (observe (x,z)) ∂k.prod l) =
      populationDR (k.real {true}) (∫ z, z.1 ∂l) (∫ z, z.2 ∂l) (q x) (a x) (b x) := by
  obtain ⟨hl, hr⟩ := DRKernelMeans_dr_arm_integrability l hy
  rw [DRKernelMeans_dr_integral_bool k l _ hi]
  have hTrue (z : ℝ × ℝ) : drScore q a b (observe (x, true, z)) =
      (b x - a x) + (z.2 - b x) / q x := by simp [drScore, observe, yObs]
  have hFalse (z : ℝ × ℝ) : drScore q a b (observe (x, false, z)) =
      (b x - a x) - (z.1 - a x) / (1 - q x) := by simp [drScore, observe, yObs]
  simp_rw [hTrue, hFalse]
  have hr' : Integrable (fun z : ℝ × ℝ => z.2 - b x) l := hr.sub (integrable_const _)
  have hl' : Integrable (fun z : ℝ × ℝ => z.1 - a x) l := hl.sub (integrable_const _)
  rw [integral_add (f := fun _ => b x - a x) (integrable_const _) (hr'.div_const _),
      integral_sub (f := fun _ => b x - a x) (integrable_const _) (hl'.div_const _)]
  rw [integral_div, integral_div]
  rw [integral_sub (f := fun z : ℝ × ℝ => z.2) (g := fun _ => b x) hr (integrable_const _),
      integral_sub (f := fun z : ℝ × ℝ => z.1) (g := fun _ => a x) hl (integrable_const _)]
  simp only [integral_const, probReal_univ, one_smul]
  unfold populationDR
  ring

noncomputable abbrev kernelProp (D : Study X) (x : X) : ℝ :=
  (condDistrib tx Prod.fst (D : Measure (FullData X)) x).real {true}

theorem kernelProp_measurable (D : Study X) : Measurable (kernelProp D) :=
  (Kernel.measurable_coe _ (measurableSet_singleton true)).ennreal_toReal

theorem kernelProp_versions (D : Study X) (hU : Unconfounded D)
    (p m0 m1 : X → ℝ) (hR : Realizes D p m0 m1) :
    p =ᵐ[(D : Measure (FullData X)).map Prod.fst] kernelProp D := by
  let μ : Measure (FullData X) := D
  let κ := aipwResponseKernel D
  have H : ∀ᵐ w ∂μ, p w.1 = kernelProp D w.1 :=
    Filter.EventuallyEq.trans hR.1 (dr_propensity_kernel D)
  have hj : μ = (μ.map Prod.fst) ⊗ₘ κ := dr_joint_factor D hU
  rw [hj] at H
  have hsec := Measure.ae_ae_of_ae_compProd (p := fun w => p w.1 = kernelProp D w.1) H
  filter_upwards [hsec] with x hx
  exact hx.exists.choose_spec

theorem kernelMean_ate_covariate (D : Study X) (hY : OutcomesInUnit D) :
    (∫ x, (kernelArmMean D true x - kernelArmMean D false x)
      ∂((D : Measure (FullData X)).map Prod.fst)) = ate D := by
  have hm := (dr_kernel_mean_measurable D true).sub (dr_kernel_mean_measurable D false)
  rw [integral_map measurable_fst.aemeasurable (f := fun x => kernelArmMean D true x - kernelArmMean D false x) hm.aestronglyMeasurable]
  exact (dr_ate_kernel D hY).symm

theorem kernelMean_ate_range (D : Study X) (hY : OutcomesInUnit D) :
    ∀ᵐ x ∂((D : Measure (FullData X)).map Prod.fst),
      kernelArmMean D true x - kernelArmMean D false x ∈ Icc (-1:ℝ) 1 := by
  have hm := (dr_kernel_mean_measurable D true).sub (dr_kernel_mean_measurable D false)
  apply (ae_map_iff measurable_fst.aemeasurable (measurableSet_Icc.preimage hm)).mpr
  filter_upwards [dr_kernel_mean_range D hY true, dr_kernel_mean_range D hY false] with x h1 h0
  change kernelArmMean D true x.1 - kernelArmMean D false x.1 ∈ Icc (-1:ℝ) 1
  exact ⟨by linarith [h1.1,h0.2], by linarith [h1.2,h0.1]⟩

theorem exactTrainingScore_mean (D : Study X) (x : Fin n → X) (train : Fin n → Bool)
    (u : TrainResponses train) (i : Fin n) (part : PartType X n) (q a b : FitType X n)
    (c : ℝ) (hc : 0 < c)
    (hY : ∀ᵐ y ∂condDistrib ypair Prod.fst (D : Measure (FullData X)) (x i),
      y.1 ∈ Icc (0:ℝ) 1 ∧ y.2 ∈ Icc (0:ℝ) 1)
    (hR : ∀ z mask R v, q z mask R v ∈ Icc c (1-c) ∧ a z mask R v ∈ Icc (0:ℝ) 1 ∧
      b z mask R v ∈ Icc (0:ℝ) 1) :
    let z := fillTraining train x u
    let R := (part x).part i
    (∫ y, exactTrainingScore part q a b train i ((x,u),y) ∂aipwResponseKernel D (x i)) =
      populationDR (kernelProp D (x i)) (kernelArmMean D false (x i)) (kernelArmMean D true (x i))
        (q z train R (x i)) (a z train R (x i)) (b z train R (x i)) := by
  dsimp only
  let k := condDistrib tx Prod.fst (D : Measure (FullData X)) (x i)
  let l := condDistrib ypair Prod.fst (D : Measure (FullData X)) (x i)
  let z := fillTraining train x u
  let R := (part x).part i
  let Q : X → ℝ := fun _ => q z train R (x i)
  let A : X → ℝ := fun _ => a z train R (x i)
  let B : X → ℝ := fun _ => b z train R (x i)
  have hqr := hR z train R (x i)
  have hm : Measurable (fun y : Bool × ℝ × ℝ => drScore Q A B (observe (x i,y))) :=
    (drScore_measurable_fixed measurable_const measurable_const measurable_const).comp
      (obs_measurable_ate.comp (measurable_const.prodMk measurable_id))
  have hi : Integrable (fun y : Bool × ℝ × ℝ => drScore Q A B (observe (x i,y))) (k.prod l) := by
    refine Integrable.of_mem_Icc (-(1/c)) (1/c) hm.aemeasurable ?_
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_Icc (a := -(1/c)) (b := 1/c) |>.preimage hm)).mpr
    refine Eventually.of_forall fun t => ?_
    filter_upwards [hY] with y hy
    refine drScore_fixed_range _ _ _ hc _ hqr.1 hqr.2.1 hqr.2.2 ?_
    cases t
    · exact hy.1
    · exact hy.2
  conv_lhs => rw [aipwResponseKernel, Kernel.prod_apply]
  exact eval_dr_integral_score k l Q A B hY hi


end MinimaxATE.Learnability
end HiddenProofPart9

section HiddenProofPart10
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace MinimaxATE.Learnability

variable {X : Type*} [MeasurableSpace X]

noncomputable def factoredStudy (μ : Measure X) [IsProbabilityMeasure μ]
    (k : Kernel X Bool) [IsMarkovKernel k] (l : Kernel X (ℝ × ℝ)) [IsMarkovKernel l] :
    Study X := ⟨μ ⊗ₘ (k ×ₖ l),inferInstance⟩

theorem factoredStudy_covariate (μ : Measure X) [IsProbabilityMeasure μ]
    (k : Kernel X Bool) [IsMarkovKernel k] (l : Kernel X (ℝ × ℝ)) [IsMarkovKernel l] :
    (factoredStudy μ k l : Measure (FullData X)).map Prod.fst = μ :=
  Measure.fst_compProd _ _

theorem factoredStudy_condDistrib (μ : Measure X) [IsProbabilityMeasure μ]
    (k : Kernel X Bool) [IsMarkovKernel k] (l : Kernel X (ℝ × ℝ)) [IsMarkovKernel l] :
    let ν : Measure (FullData X) := factoredStudy μ k l
    (condDistrib tx Prod.fst ν =ᵐ[μ] k) ∧ (condDistrib ypair Prod.fst ν =ᵐ[μ] l) ∧
      (condDistrib (fun w : FullData X => (tx w,ypair w)) Prod.fst ν =ᵐ[μ] k ×ₖ l) := by
  let ν : Measure (FullData X) := factoredStudy μ k l
  have he : ν.map Prod.fst = μ := factoredStudy_covariate μ k l
  have h₀ : ν.map (fun x : FullData X => (x.1,tx x)) = μ ⊗ₘ k := by
    change (μ ⊗ₘ (k ×ₖ l)).map (Prod.map id Prod.fst) = _
    rw [← Measure.compProd_map measurable_fst]
    rw [← Kernel.fst_eq,Kernel.fst_prod]
  have h₁ : ν.map (fun x : FullData X => (x.1,ypair x)) = μ ⊗ₘ l := by
    change (μ ⊗ₘ (k ×ₖ l)).map (Prod.map id Prod.snd) = _
    rw [← Measure.compProd_map measurable_snd]
    rw [← Kernel.snd_eq,Kernel.snd_prod]
  have hj : ν.map (fun x : FullData X => (x.1,(tx x,ypair x))) = μ ⊗ₘ (k ×ₖ l) := by
    convert Measure.map_id using 2 <;> rfl
  change (condDistrib tx Prod.fst ν =ᵐ[μ] k) ∧ (condDistrib ypair Prod.fst ν =ᵐ[μ] l) ∧
      (condDistrib (fun w : FullData X => (tx w,ypair w)) Prod.fst ν =ᵐ[μ] k ×ₖ l)
  have H₀ : ν.map (fun x : FullData X => (x.1,tx x)) = ν.map Prod.fst ⊗ₘ k := by simpa only [he] using h₀
  have H₁ : ν.map (fun x : FullData X => (x.1,ypair x)) = ν.map Prod.fst ⊗ₘ l := by simpa only [he] using h₁
  have Hj : ν.map (fun x : FullData X => (x.1,(tx x,ypair x))) = ν.map Prod.fst ⊗ₘ (k ×ₖ l) := by simpa only [he] using hj
  have ek := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable measurable_fst measurable_snd.fst H₀
  have el := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable measurable_fst measurable_snd.snd H₁
  have ekl := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable measurable_fst
    (measurable_snd.fst.prodMk measurable_snd.snd) Hj
  rw [he] at ek el ekl
  exact ⟨ek,el,ekl⟩

theorem factoredStudy_unconfounded (μ : Measure X) [IsProbabilityMeasure μ]
    (k : Kernel X Bool) [IsMarkovKernel k] (l : Kernel X (ℝ × ℝ)) [IsMarkovKernel l] :
    Unconfounded (factoredStudy μ k l) := by
  let ν : Measure (FullData X) := factoredStudy μ k l
  have hX : ν.map Prod.fst = μ := factoredStudy_covariate μ k l
  obtain ⟨hk,hl,hkl⟩ := factoredStudy_condDistrib μ k l
  change condDistrib tx Prod.fst ν =ᵐ[μ] k at hk
  change condDistrib ypair Prod.fst ν =ᵐ[μ] l at hl
  change condDistrib (fun w : FullData X => (tx w,ypair w)) Prod.fst ν =ᵐ[μ] k ×ₖ l at hkl
  have Hk : condDistrib tx Prod.fst ν =ᵐ[ν.map Prod.fst] k := by simpa only [hX] using hk
  have Hl : condDistrib ypair Prod.fst ν =ᵐ[ν.map Prod.fst] l := by simpa only [hX] using hl
  have Hkl : condDistrib (fun w : FullData X => (tx w,ypair w)) Prod.fst ν =ᵐ[ν.map Prod.fst] k ×ₖ l := by simpa only [hX] using hkl
  have h₀ := ae_of_ae_map (μ := ν) measurable_fst.aemeasurable Hk
  have h₁ := ae_of_ae_map (μ := ν) measurable_fst.aemeasurable Hl
  have hj := ae_of_ae_map (μ := ν) measurable_fst.aemeasurable Hkl
  intro A B hB
  have hA : MeasurableSet A := Set.to_countable A |>.measurableSet
  have hkA := condDistrib_ae_eq_condExp (μ := ν) (X := Prod.fst) (Y := tx) measurable_fst measurable_snd.fst hA
  have hlB := condDistrib_ae_eq_condExp (μ := ν) (X := Prod.fst) (Y := ypair) measurable_fst measurable_snd.snd hB
  have hjAB := condDistrib_ae_eq_condExp (μ := ν) (X := Prod.fst)
    (Y := fun w : FullData X => (tx w,ypair w)) measurable_fst
    (measurable_snd.fst.prodMk measurable_snd.snd) (hA.prod hB)
  have he : (fun w : FullData X =>
      {w' : FullData X | w'.2.1 ∈ A}.indicator (fun _ => (1:ℝ)) w *
      {w' : FullData X | (w'.2.2.1,w'.2.2.2) ∈ B}.indicator (fun _ => (1:ℝ)) w) =
      ((fun w : FullData X => (tx w,ypair w)) ⁻¹' (A ×ˢ B)).indicator (fun _ => 1) := by
    funext w
    by_cases h : tx w ∈ A <;> by_cases h' : ypair w ∈ B <;>
      simp [Set.indicator,mem_prod,h,h',tx,ypair] at *
  rw [he]
  filter_upwards [h₀,h₁,hj,hkA,hlB,hjAB] with w ew₀ ew₁ ewj e₀ e₁ ej
  change condExp (sigmaX X) ν
      (((fun a : FullData X => (tx a,ypair a)) ⁻¹' (A ×ˢ B)).indicator (fun _ => 1)) w =
      condExp (sigmaX X) ν ((tx ⁻¹' A).indicator (fun _ => 1)) w *
      condExp (sigmaX X) ν ((ypair ⁻¹' B).indicator (fun _ => 1)) w
  change _ = _ at e₀ e₁ ej
  rw [← ej,← e₀,← e₁,ew₀,ew₁,ewj]
  rw [measureReal_def,Kernel.prod_apply_prod,ENNReal.toReal_mul,← measureReal_def,← measureReal_def]

end MinimaxATE.Learnability
end HiddenProofPart10

section HiddenProofPart11
open scoped BigOperators
open BartlettNN.Margin

namespace MinimaxATE.Learnability

/-- Two-bit Fourier weights. The first bit controls treatment, the second the treated outcome. -/
noncomputable def lowerWeight (v w : ℝ) (t s : Bool) : ℝ :=
  (1 + pm s*v + pm t*pm s*w)/4

noncomputable def lowerAverage (v w : ℝ) (g : Bool → Bool → ℝ) : ℝ :=
  ∑ t : Bool, ∑ s : Bool, lowerWeight v w t s * g t s

theorem lowerWeight_nonneg {v w : ℝ} (h : |v|+|w| ≤ 1) (t s : Bool) :
    0 ≤ lowerWeight v w t s := by
  have hv := neg_abs_le v
  have hV := le_abs_self v
  have hw := neg_abs_le w
  have hW := le_abs_self w
  cases t <;> cases s <;> norm_num [lowerWeight,pm] <;> linarith

theorem lowerAverage_const (v w k : ℝ) : lowerAverage v w (fun _ _ => k) = k := by
  simp [lowerAverage,lowerWeight,pm]
  ring

theorem lowerAverage_fourier (v w A B C D : ℝ) :
    lowerAverage v w (fun t s => A+B*pm t+C*pm s+D*pm t*pm s) = A+C*v+D*w := by
  simp [lowerAverage,lowerWeight,pm]
  ring

theorem lowerAverage_prop (v w a d : ℝ) :
    lowerAverage v w (fun t _ => a+d*pm t) = a := by
  simpa using lowerAverage_fourier v w a d 0 0

theorem lowerAverage_outcome (v w b e : ℝ) :
    lowerAverage v w (fun _ s => b+e*pm s) = b+e*v := by
  simpa using lowerAverage_fourier v w b 0 e 0

theorem lowerAverage_treated (v w a d b e : ℝ) :
    lowerAverage v w (fun t s => (a+d*pm t)*(b+e*pm s)) = a*b+a*e*v+d*e*w := by
  calc
    _ = lowerAverage v w (fun t s => a*b+(d*b)*pm t+(a*e)*pm s+(d*e)*pm t*pm s) := by
      congr 1; funext t s; ring
    _ = _ := lowerAverage_fourier v w _ _ _ _

noncomputable def lowerPriorV (alternate : Bool) (a d : ℝ) : ℝ :=
  if alternate then d/(2*a) else 0

noncomputable def lowerPriorW (alternate : Bool) : ℝ :=
  if alternate then -1/2 else 0

theorem lowerPrior_nonneg {a d : ℝ} (ha : 0 < a) (hd : 0 ≤ d) (hda : d ≤ a)
    (j t s : Bool) :
    0 ≤ lowerWeight (lowerPriorV j a d) (lowerPriorW j) t s := by
  apply lowerWeight_nonneg
  cases j
  · norm_num [lowerPriorV,lowerPriorW]
  · have H : d/(2*a) ≤ (1:ℝ)/2 := (div_le_iff₀ (by positivity)).2 (by linarith)
    have h₀ : 0 ≤ d/(2*a) := by positivity
    norm_num [lowerPriorV,lowerPriorW,abs_of_nonneg h₀]
    linarith

theorem lowerPrior_mass (j : Bool) (a d : ℝ) :
    ∑ t : Bool, ∑ s : Bool, lowerWeight (lowerPriorV j a d) (lowerPriorW j) t s = 1 := by
  simpa [lowerAverage] using lowerAverage_const (lowerPriorV j a d) (lowerPriorW j) 1

/-- A Bernoulli treatment/outcome observation is specified by its four atom masses. -/
def lowerObsMass (p m0 m1 : ℝ) (t y : Bool) : ℝ :=
  if t then p*(if y then m1 else 1-m1) else (1-p)*(if y then m0 else 1-m0)

theorem lowerObsMass_affine (p m0 m1 : ℝ) (t y : Bool) :
    lowerObsMass p m0 m1 t y =
      (if t then (if y then p*m1 else p-p*m1)
       else (if y then m0-p*m0 else 1-m0-p+p*m0)) := by
  cases t <;> cases y <;> simp [lowerObsMass] <;> ring

/-- Both priors produce the same four observed masses at one covariate. -/
theorem lowerPrior_obs_eq (j t y : Bool) {a d b e m0 : ℝ} (ha : 0 < a) :
    lowerAverage (lowerPriorV j a d) (lowerPriorW j)
      (fun r s => lowerObsMass (a+d*pm r) m0 (b+e*pm s) t y) =
      lowerObsMass a m0 b t y := by
  cases j <;> cases t <;> cases y <;>
    simp [lowerAverage,lowerWeight,pm,lowerPriorV,lowerPriorW,lowerObsMass] <;>
    field_simp <;> ring

/-- The two priors shift the mean effect while matching the observable mixture. -/
theorem lowerPrior_effect_gap {a d b e m0 κ γ : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hκ : 0 < κ) (hγ : 0 < γ) (hd : κ ≤ d) (he : γ ≤ e) :
    κ*γ/2 ≤
      lowerAverage (lowerPriorV true a d) (lowerPriorW true) (fun _ s => b+e*pm s-m0) -
      lowerAverage (lowerPriorV false a d) (lowerPriorW false) (fun _ s => b+e*pm s-m0) := by
  have H (j : Bool) :
      lowerAverage (lowerPriorV j a d) (lowerPriorW j) (fun _ s => b+e*pm s-m0) =
      b-m0+e*(lowerPriorV j a d) := by
    calc
      _ = lowerAverage (lowerPriorV j a d) (lowerPriorW j) (fun _ s => (b-m0)+e*pm s) := by
        congr 1; funext t s; ring
      _ = _ := lowerAverage_outcome _ _ _ _
  rw [H true,H false]
  simp only [lowerPriorV,if_true,Bool.false_eq_true,if_false,mul_zero,add_zero,add_sub_cancel_left]
  have hda : d/2 ≤ d/(2*a) := by
    apply (le_div_iff₀ (by positivity)).2
    nlinarith only [mul_nonneg (hκ.le.trans hd) (sub_nonneg.mpr ha1)]
  have he0 : 0 ≤ e := hγ.le.trans he
  calc
    _ ≤ e*(d/2) := by
      have h := mul_le_mul hd he hγ.le (hκ.le.trans hd)
      nlinarith only [h]
    _ ≤ _ := mul_le_mul_of_nonneg_left hda he0

end MinimaxATE.Learnability
end HiddenProofPart11

section HiddenProofPart12
open MeasureTheory ProbabilityTheory Set Filter unitInterval
open scoped ENNReal NNReal

namespace MinimaxATE.Learnability

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

noncomputable def lowerBinaryKernel (lo hi : Y) (p : X → ℝ) (hp : Measurable p)
    (hr : ∀ x, p x ∈ Icc (0:ℝ) 1) : Kernel X Y where
  toFun x := ProbabilityTheory.bernoulliMeasure hi lo ⟨p x,hr x⟩
  measurable' := by
    classical
    apply Measure.measurable_of_measurable_coe
    intro A hA
    have hg : Measurable (fun x => (⟨p x,hr x⟩ : I)) := hp.subtype_mk
    have ha : Measurable (fun x => ((toNNReal (⟨p x,hr x⟩ : I)):ℝ≥0∞)) :=
      (toNNReal_continuous.measurable.comp hg).coe_nnreal_ennreal
    have hb : Measurable (fun x => ((toNNReal (σ (⟨p x,hr x⟩ : I))):ℝ≥0∞)) :=
      (toNNReal_continuous.measurable.comp (unitInterval.continuous_symm.measurable.comp hg)).coe_nnreal_ennreal
    simp_rw [ProbabilityTheory.bernoulliMeasure_apply _ hA]
    split_ifs <;> first | exact ha | exact hb | exact measurable_const

instance (lo hi : Y) (p : X → ℝ) (hp : Measurable p) (hr : ∀ x, p x ∈ Icc (0:ℝ) 1) :
    IsMarkovKernel (lowerBinaryKernel lo hi p hp hr) :=
  ⟨fun _ => by change IsProbabilityMeasure (ProbabilityTheory.bernoulliMeasure _ _ _); infer_instance⟩

theorem lowerBinaryKernel_real {lo hi : Y} {p : X → ℝ} (hp : Measurable p)
    (hr : ∀ x, p x ∈ Icc (0:ℝ) 1) (x : X) (A : Set Y) (hA : MeasurableSet A) [DecidablePred (· ∈ A)] :
    (lowerBinaryKernel lo hi p hp hr x).real A =
      if hi ∈ A then if lo ∈ A then 1 else p x else if lo ∈ A then 1-p x else 0 := by
  classical
  change (ProbabilityTheory.bernoulliMeasure hi lo (⟨p x,hr x⟩ : I)).real A = _
  rw [ProbabilityTheory.bernoulliMeasure_real_apply _ hA]
  simp only [unitInterval.coe_toNNReal] <;> rfl

theorem lowerBinaryKernel_integral [MeasurableSingletonClass Y] (lo hi : Y) (p : X → ℝ) (hp : Measurable p)
    (hr : ∀ x, p x ∈ Icc (0:ℝ) 1) (x : X) (f : Y → ℝ) :
    ∫ y, f y ∂lowerBinaryKernel lo hi p hp hr x = p x*f hi+(1-p x)*f lo := by
  change (∫ y, f y ∂ProbabilityTheory.bernoulliMeasure hi lo (⟨p x,hr x⟩ : I)) = _
  rw [integral_bernoulliMeasure]
  rfl

theorem lowerBinaryKernel_unit (p : X → ℝ) (hp : Measurable p) (hr : ∀ x, p x ∈ Icc (0:ℝ) 1) (x : X) :
    ∀ᵐ y ∂lowerBinaryKernel (0:ℝ) 1 p hp hr x, y ∈ Icc (0:ℝ) 1 := by
  rw [ae_iff]
  change lowerBinaryKernel (0:ℝ) 1 p hp hr x ((Icc (0:ℝ) 1)ᶜ) = 0
  classical
  change ProbabilityTheory.bernoulliMeasure (1:ℝ) 0 (⟨p x,hr x⟩ : I) ((Icc (0:ℝ) 1)ᶜ) = 0
  rw [ProbabilityTheory.bernoulliMeasure_apply _ measurableSet_Icc.compl]
  norm_num

end MinimaxATE.Learnability
end HiddenProofPart12

section HiddenProofPart13
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace MinimaxATE.Learnability

variable {X : Type*} [MeasurableSpace X]

structure LowerUnitFn (X : Type*) [MeasurableSpace X] where
  val : X → ℝ
  measurable : Measurable val
  range : ∀ x, val x ∈ Icc (0:ℝ) 1

noncomputable abbrev LowerUnitFn.bernoulli (p : LowerUnitFn X) {Y : Type*} [MeasurableSpace Y]
    (lo hi : Y) : Kernel X Y :=
  lowerBinaryKernel lo hi p.val p.measurable p.range

noncomputable abbrev lowerTreatment (p : LowerUnitFn X) : Kernel X Bool := p.bernoulli false true

noncomputable abbrev lowerPotentials (m0 m1 : LowerUnitFn X) : Kernel X (ℝ × ℝ) :=
  m0.bernoulli (0:ℝ) 1 ×ₖ m1.bernoulli (0:ℝ) 1

noncomputable abbrev lowerBinaryStudy (μ : Measure X) [IsProbabilityMeasure μ]
    (p m0 m1 : LowerUnitFn X) : Study X := factoredStudy μ (lowerTreatment p) (lowerPotentials m0 m1)

theorem lowerPotentials_unit (m0 m1 : LowerUnitFn X) (x : X) :
    ∀ᵐ y ∂lowerPotentials m0 m1 x, y.1 ∈ Icc (0:ℝ) 1 ∧ y.2 ∈ Icc (0:ℝ) 1 := by
  rw [Kernel.prod_apply]
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod measurableSet_Icc)).2
  filter_upwards [lowerBinaryKernel_unit m0.val m0.measurable m0.range x] with y hy
  filter_upwards [lowerBinaryKernel_unit m1.val m1.measurable m1.range x] with z hz
  exact ⟨hy,hz⟩

theorem lowerBinaryStudy_unit (μ : Measure X) [IsProbabilityMeasure μ] (p m0 m1 : LowerUnitFn X) :
    OutcomesInUnit (lowerBinaryStudy μ p m0 m1) := by
  change ∀ᵐ w : FullData X ∂μ ⊗ₘ (lowerTreatment p ×ₖ lowerPotentials m0 m1),
    w.2.2.1 ∈ Icc (0:ℝ) 1 ∧ w.2.2.2 ∈ Icc (0:ℝ) 1
  apply Measure.ae_compProd_of_ae_ae
    ((measurableSet_Icc.preimage measurable_snd.snd.fst).inter
      (measurableSet_Icc.preimage measurable_snd.snd.snd))
  filter_upwards with x
  rw [Kernel.prod_apply]
  exact (Measure.ae_prod_iff_ae_ae ((measurableSet_Icc.prod measurableSet_Icc).preimage measurable_snd)).2
    (Filter.Eventually.of_forall fun _ => lowerPotentials_unit m0 m1 x)

theorem lowerPotentials_outArm (m0 m1 : LowerUnitFn X) (x : X) (b : Bool) :
    (∫ y, outArm b y ∂lowerPotentials m0 m1 x) = if b then m1.val x else m0.val x := by
  cases b
  · change (∫ y : ℝ × ℝ, y.1 ∂lowerPotentials m0 m1 x) = m0.val x
    have H := integral_map (μ := lowerPotentials m0 m1 x) measurable_fst.aemeasurable
      (f := id) measurable_id.aestronglyMeasurable
    simp only [id_eq] at H
    rw [← H,← Kernel.fst_apply,Kernel.fst_prod,lowerBinaryKernel_integral]
    simp
  · change (∫ y : ℝ × ℝ, y.2 ∂lowerPotentials m0 m1 x) = m1.val x
    have H := integral_map (μ := lowerPotentials m0 m1 x) measurable_snd.aemeasurable
      (f := id) measurable_id.aestronglyMeasurable
    simp only [id_eq] at H
    rw [← H,← Kernel.snd_apply,Kernel.snd_prod,lowerBinaryKernel_integral]
    simp

theorem lowerBinaryStudy_realizes (μ : Measure X) [IsProbabilityMeasure μ] (p m0 m1 : LowerUnitFn X) :
    Realizes (lowerBinaryStudy μ p m0 m1) p.val m0.val m1.val := by
  classical
  let D := lowerBinaryStudy μ p m0 m1
  let ν : Measure (FullData X) := D
  obtain ⟨hk,hl,_⟩ := factoredStudy_condDistrib μ (lowerTreatment p) (lowerPotentials m0 m1)
  have he : ν.map Prod.fst = μ := factoredStudy_covariate μ _ _
  have Hk : condDistrib tx Prod.fst ν =ᵐ[ν.map Prod.fst] lowerTreatment p := by simpa only [he] using hk
  have Hl : condDistrib ypair Prod.fst ν =ᵐ[ν.map Prod.fst] lowerPotentials m0 m1 := by simpa only [he] using hl
  have hk' := ae_of_ae_map (μ := ν) measurable_fst.aemeasurable Hk
  have hl' := ae_of_ae_map (μ := ν) measurable_fst.aemeasurable Hl
  constructor
  · filter_upwards [dr_propensity_kernel D,hk'] with w hw hkw
    rw [hw,hkw,lowerBinaryKernel_real p.measurable p.range w.1 _ (measurableSet_singleton true)]
    simp
  · have hY := lowerBinaryStudy_unit μ p m0 m1
    have hU := factoredStudy_unconfounded μ (lowerTreatment p) (lowerPotentials m0 m1)
    filter_upwards [dr_outcome_kernel D hY hU,hl'] with w hw hlw
    rw [hw,hlw,lowerPotentials_outArm]

theorem lowerBinaryStudy_in_class (μ : Measure X) [IsProbabilityMeasure μ] (p m0 m1 : LowerUnitFn X)
    {P M : Set (X → ℝ)} {c : ℝ} (hp : p.val ∈ P) (h0 : m0.val ∈ M) (h1 : m1.val ∈ M)
    (hr : ∀ x, p.val x ∈ Icc c (1-c)) :
    lowerBinaryStudy μ p m0 m1 ∈ DClass P M c := by
  have hR := lowerBinaryStudy_realizes μ p m0 m1
  refine ⟨lowerBinaryStudy_unit μ p m0 m1,factoredStudy_unconfounded μ (lowerTreatment p)
    (lowerPotentials m0 m1),?_,p.val,hp,m0.val,h0,m1.val,h1,hR⟩
  filter_upwards [hR.1] with w hw
  change propensityAtX (lowerBinaryStudy μ p m0 m1) w ∈ Icc c (1-c)
  rw [← hw]
  exact hr w.1

theorem lowerBinaryStudy_ate (μ : Measure X) [IsProbabilityMeasure μ] (p m0 m1 : LowerUnitFn X) :
    ate (lowerBinaryStudy μ p m0 m1) = ∫ x, m1.val x-m0.val x ∂μ := by
  classical
  let D := lowerBinaryStudy μ p m0 m1
  let ν : Measure (FullData X) := D
  obtain ⟨_,hl,_⟩ := factoredStudy_condDistrib μ (lowerTreatment p) (lowerPotentials m0 m1)
  have he : ν.map Prod.fst = μ := factoredStudy_covariate μ _ _
  rw [← kernelMean_ate_covariate D (lowerBinaryStudy_unit μ p m0 m1),he]
  apply integral_congr_ae
  filter_upwards [hl] with x hx
  change (∫ y, outArm true y ∂condDistrib ypair Prod.fst ν x) -
    (∫ y, outArm false y ∂condDistrib ypair Prod.fst ν x) = _
  rw [hx,lowerPotentials_outArm,lowerPotentials_outArm]
  rfl

end MinimaxATE.Learnability
end HiddenProofPart13

section HiddenProofPart14
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace MinimaxATE.Learnability

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable [MeasurableSingletonClass Y]

def lowerBit (b : Bool) : ℝ := if b then 1 else 0

def lowerBitMass (p : ℝ) (b : Bool) : ℝ := if b then p else 1-p

theorem lowerBitMass_nonneg {p : ℝ} (h : p ∈ Icc (0:ℝ) 1) (b : Bool) :
    0 ≤ lowerBitMass p b := by cases b <;> simp [lowerBitMass,h.1,h.2]

theorem lowerBinaryKernel_atom {lo hi : Y} (hne : lo ≠ hi) (p : LowerUnitFn X) (x : X) (b : Bool) :
    p.bernoulli lo hi x {if b then hi else lo} = ENNReal.ofReal (lowerBitMass (p.val x) b) := by
  classical
  have H := lowerBinaryKernel_real (lo := lo) (hi := hi) p.measurable p.range x
    {if b then hi else lo} (measurableSet_singleton _)
  rw [← ENNReal.ofReal_toReal (measure_ne_top (p.bernoulli lo hi x) _)]
  change ENNReal.ofReal ((p.bernoulli lo hi x).real _) = _
  rw [H]
  cases b <;> simp [lowerBitMass,hne,Ne.symm hne]

theorem lowerObsMass_eq_bit (p m0 m1 : ℝ) (t y : Bool) :
    lowerObsMass p m0 m1 t y = lowerBitMass p t * lowerBitMass (if t then m1 else m0) y := by
  cases t <;> rfl

theorem lowerObsMass_nonneg {p m0 m1 : ℝ}
    (hp : p ∈ Icc (0:ℝ) 1) (h0 : m0 ∈ Icc (0:ℝ) 1) (h1 : m1 ∈ Icc (0:ℝ) 1)
    (t y : Bool) : 0 ≤ lowerObsMass p m0 m1 t y := by
  rw [lowerObsMass_eq_bit]
  exact mul_nonneg (lowerBitMass_nonneg hp _) (lowerBitMass_nonneg (by cases t <;> assumption) _)

theorem lowerBinaryStudy_obs_atom [MeasurableSingletonClass X] (μ : Measure X) [IsProbabilityMeasure μ]
    (p m0 m1 : LowerUnitFn X) (x : X) (t y : Bool) :
    observedLaw (lowerBinaryStudy μ p m0 m1) {(x,t,lowerBit y)} =
      μ {x} * ENNReal.ofReal (lowerObsMass (p.val x) (m0.val x) (m1.val x) t y) := by
  classical
  let k := lowerTreatment p
  let l := lowerPotentials m0 m1
  let E := (observe (X := X)) ⁻¹' {(x,t,lowerBit y)}
  have hE : MeasurableSet E := obs_measurable_ate (measurableSet_singleton (x,t,lowerBit y))
  unfold observedLaw
  rw [Measure.map_apply obs_measurable_ate (measurableSet_singleton _)]
  change (μ ⊗ₘ (k ×ₖ l)) E = _
  rw [Measure.compProd_apply hE]
  have hInt z : (k ×ₖ l) z (Prod.mk z ⁻¹' E) =
      ({x} : Set X).indicator (fun _ => ENNReal.ofReal (lowerObsMass (p.val x) (m0.val x) (m1.val x) t y)) z := by
    by_cases hz : z = x
    · subst z
      rw [Set.indicator_of_mem (by simp)]
      have hset : Prod.mk x ⁻¹' E = {t} ×ˢ
          (if t then (univ : Set ℝ) ×ˢ {lowerBit y} else {lowerBit y} ×ˢ (univ : Set ℝ)) := by
        ext u
        rcases u with ⟨b,v,w⟩
        cases t <;> cases b <;> simp [E,observe,yObs,mem_prod]
      rw [hset,Kernel.prod_apply_prod]
      have hT : k x {t} = ENNReal.ofReal (lowerBitMass (p.val x) t) := by
        simpa [k,lowerTreatment] using (lowerBinaryKernel_atom (lo := false) (hi := true) (by decide) p x t)
      have hM (m : LowerUnitFn X) :
          m.bernoulli (0:ℝ) 1 x {lowerBit y} = ENNReal.ofReal (lowerBitMass (m.val x) y) :=
        lowerBinaryKernel_atom (by norm_num) m x y
      rw [hT,lowerObsMass_eq_bit,ENNReal.ofReal_mul (lowerBitMass_nonneg (p.range x) t)]
      cases t <;> simp only [Bool.false_eq_true,if_false,if_true,l,lowerPotentials,
        Kernel.prod_apply_prod,measure_univ,one_mul,mul_one,hM]
    · rw [Set.indicator_of_notMem (by simpa using hz)]
      rw [show Prod.mk z ⁻¹' E = ∅ by
        ext u
        simp [E,observe,hz]]
      exact measure_empty
  simp_rw [hInt]
  rw [lintegral_indicator (measurableSet_singleton x)]
  simp [mul_comm]

end MinimaxATE.Learnability
end HiddenProofPart14

section HiddenProofPart15
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal BigOperators

namespace MinimaxATE.Learnability

noncomputable def seedIndex (N : ℕ) (hN : 0 < N) (t : ℝ) : Fin N :=
  ⟨⌊(N:ℝ)*t⌋₊ % N, Nat.mod_lt _ hN⟩

private theorem realNatFloor_measurable : Measurable (Nat.floor : ℝ → ℕ) := by
  intro t _
  have he : (Nat.floor : ℝ → ℕ) ⁻¹' t =
    ⋃ k : t, {x : ℝ | ⌊x⌋₊ = k.1} := by
    ext x
    simp [Set.mem_iUnion,Set.mem_preimage]
  rw [he]
  refine MeasurableSet.iUnion fun k => ?_
  by_cases hk : k.1 = 0
  · simp only [hk, Nat.floor_eq_zero]
    exact measurableSet_Iio (a := (1:ℝ))
  · have hh : {x : ℝ | ⌊x⌋₊ = k.1} = Ico (k.1:ℝ) ((k.1:ℝ)+1) := by
      ext x
      exact Nat.floor_eq_iff' hk
    rw [hh]
    exact measurableSet_Ico

theorem seedIndex_measurable (N : ℕ) (hN : 0 < N) : Measurable (seedIndex N hN) :=
  (measurable_of_countable (fun k : ℕ => (⟨k % N,Nat.mod_lt _ hN⟩ : Fin N))).comp
    (realNatFloor_measurable.comp (measurable_const.mul measurable_id))

theorem seedIndex_fiber (N : ℕ) (hN : 0 < N) (j : Fin N) :
    seedIndex N hN ⁻¹' {j} ∩ Ico (0:ℝ) 1 =
      Ico ((j.1:ℝ)/N) (((j.1:ℝ)+1)/N) := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hj : (j.1:ℝ)+1 ≤ N := by exact_mod_cast (show j.1+1 ≤ N by omega)
  ext t
  change (seedIndex N hN t = j ∧ 0 ≤ t ∧ t < 1) ↔ _
  constructor
  · rintro ⟨he,h0,h1⟩
    have hF : ⌊(N:ℝ)*t⌋₊ < N :=
      (Nat.floor_lt (mul_nonneg hn.le h0)).2 (by nlinarith only [mul_lt_mul_of_pos_left h1 hn])
    have he' : ⌊(N:ℝ)*t⌋₊ = j.1 := by
      have hh := congrArg Fin.val he
      simpa only [seedIndex,Nat.mod_eq_of_lt hF] using hh
    rcases (Nat.floor_eq_iff (mul_nonneg hn.le h0)).1 he' with ⟨hl,hu⟩
    exact ⟨(div_le_iff₀ hn).2 (by linarith), (lt_div_iff₀ hn).2 (by linarith)⟩
  · rintro ⟨hl,hu⟩
    have h0 := le_trans (div_nonneg (Nat.cast_nonneg j.1) hn.le) hl
    have hle : ((j.1:ℝ)+1) / N ≤ 1 := (div_le_iff₀ hn).2 (by simpa using hj)
    have h1 := hu.trans_le hle
    refine ⟨?_,h0,h1⟩
    have he' : ⌊(N:ℝ)*t⌋₊ = j.1 :=
      (Nat.floor_eq_iff (mul_nonneg hn.le h0)).2
        ⟨by linarith only [(div_le_iff₀ hn).1 hl],by linarith only [(lt_div_iff₀ hn).1 hu]⟩
    apply Fin.ext
    simp [seedIndex,he',Nat.mod_eq_of_lt j.isLt]

theorem seedIndex_measure (N : ℕ) (hN : 0 < N) (j : Fin N) :
    ((volume.restrict (Icc (0:ℝ) 1)).map (seedIndex N hN)) {j} = (N:ℝ≥0∞)⁻¹ := by
  rw [← restrict_Ico_eq_restrict_Icc, Measure.map_apply (seedIndex_measurable N hN) (measurableSet_singleton j),
    Measure.restrict_apply ((measurableSet_singleton j).preimage (seedIndex_measurable N hN)),
    seedIndex_fiber,Real.volume_Ico]
  rw [show (((j.1:ℝ)+1)/N)-((j.1:ℝ)/N) = (N:ℝ)⁻¹ by ring, ENNReal.ofReal_inv_of_pos (by exact_mod_cast hN)]
  simp

private theorem drMask_nonempty (n : ℕ) : Nonempty (Fin n → Bool) := ⟨fun _ => false⟩

noncomputable def seedMask (n : ℕ) (t : ℝ) : Fin n → Bool :=
  letI := drMask_nonempty n
  let e := Fintype.equivFin (Fin n → Bool)
  e.symm (seedIndex _ Fintype.card_pos t)

theorem seedMask_measurable (n : ℕ) : Measurable (seedMask n) := by
  letI := drMask_nonempty n
  exact (measurable_of_countable (Fintype.equivFin (Fin n → Bool)).symm).comp
    (seedIndex_measurable _ Fintype.card_pos)

theorem seedMask_measure (n : ℕ) :
    (volume.restrict (Icc (0:ℝ) 1)).map (seedMask n) = maskLaw n := by
  letI := drMask_nonempty n
  apply Measure.ext_of_singleton
  intro b
  let e := Fintype.equivFin (Fin n → Bool)
  let N := Fintype.card (Fin n → Bool)
  have he : seedMask n ⁻¹' {b} = seedIndex N Fintype.card_pos ⁻¹' {e b} := by
    ext t
    change e.symm (seedIndex N Fintype.card_pos t) = b ↔ seedIndex N Fintype.card_pos t = e b
    exact e.symm_apply_eq
  rw [Measure.map_apply (seedMask_measurable n) (measurableSet_singleton b),he,
    ← Measure.map_apply (seedIndex_measurable N Fintype.card_pos) (measurableSet_singleton (e b)),
    seedIndex_measure]
  haveI : IsProbabilityMeasure fairCoin := by unfold fairCoin; infer_instance
  have hcoin (a : Bool) : fairCoin {a} = (2:ℝ≥0∞)⁻¹ := by
    simp [fairCoin, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a),
      PMF.uniformOfFintype_apply]
  rw [Measure.pi_singleton]
  simp only [hcoin,Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  unfold N
  simp [Fintype.card_fun, Fintype.card_bool, ENNReal.inv_pow]

theorem sampleLaw_seedMask {X : Type*} [MeasurableSpace X] (D : Study X) (n : ℕ) :
    (sampleLaw D n).map (Prod.map id (seedMask n)) = splitSampleLaw D n := by
  haveI : IsProbabilityMeasure (observedLaw D) := Measure.isProbabilityMeasure_map obs_measurable_ate.aemeasurable
  haveI : IsFiniteMeasure (volume.restrict (Icc (0:ℝ) 1)) := ⟨by simp [Real.volume_Icc]⟩
  rw [sampleLaw,← Measure.map_prod_map _ _ measurable_id (seedMask_measurable n),
    Measure.map_id,seedMask_measure]
  rfl

end MinimaxATE.Learnability
end HiddenProofPart15

section HiddenProofPart16
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace MinimaxATE.Learnability

variable {I J : Type*} [Fintype I] [Nonempty I] [MeasurableSpace I] [MeasurableSingletonClass I]
  [Fintype J]

noncomputable abbrev finiteUniform : Measure I := (PMF.uniformOfFintype I).toMeasure

theorem finiteUniform_singleton (a : I) :
    (finiteUniform : Measure I) {a} = (Fintype.card I : ℝ≥0∞)⁻¹ := by
  simp [finiteUniform,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a),
    PMF.uniformOfFintype_apply]

private theorem uniform_pair_atom {i j : J} (hij : i ≠ j) (a : I) :
    (Measure.pi (fun _ : J => (finiteUniform : Measure I))) {w | w i = a ∧ w j = a} =
      (Fintype.card I : ℝ≥0∞)⁻¹ * (Fintype.card I : ℝ≥0∞)⁻¹ := by
  classical
  have he : {w : J → I | w i = a ∧ w j = a} =
      (({i,j} : Finset J) : Set J).pi (fun _ => ({a} : Set I)) := by
    ext x
    simp [Set.mem_pi,Finset.mem_insert,Finset.mem_singleton,or_imp,forall_and]
  rw [he,Measure.pi_pi_finset]
  rw [Finset.prod_insert (by simpa using hij),Finset.prod_singleton,finiteUniform_singleton]

private theorem uniform_pair_collision {i j : J} (hij : i ≠ j) :
    (Measure.pi (fun _ : J => (finiteUniform : Measure I))) {w | w i = w j} ≤
      (Fintype.card I : ℝ≥0∞)⁻¹ := by
  let μ := Measure.pi (fun _ : J => (finiteUniform : Measure I))
  have he : {w : J → I | w i = w j} = ⋃ a : I, {w | w i = a ∧ w j = a} := by
    ext x
    simp only [mem_setOf_eq,mem_iUnion]
    exact ⟨fun h => ⟨x i,rfl,h.symm⟩,fun ⟨a,h₀,h₁⟩ => h₀.trans h₁.symm⟩
  rw [he]
  refine (measure_iUnion_fintype_le _ _).trans ?_
  simp only [uniform_pair_atom hij,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hK : (Fintype.card I : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [← mul_assoc,ENNReal.mul_inv_cancel hK (by finiteness),one_mul]

/-- With n independent uniform draws from K strata, a repeated stratum has probability
at most n²/K. This loose birthday bound suffices for the minimax impossibility argument. -/
theorem finiteUniform_collision_bound :
    (Measure.pi (fun _ : J => (finiteUniform : Measure I))) {w | ¬Function.Injective w} ≤
      (Fintype.card J : ℝ≥0∞)^2 * (Fintype.card I : ℝ≥0∞)⁻¹ := by
  classical
  let μ := Measure.pi (fun _ : J => (finiteUniform : Measure I))
  let C (p : J × J) : Set (J → I) := if p.1 = p.2 then ∅ else {w | w p.1 = w p.2}
  have he : {w : J → I | ¬Function.Injective w} = ⋃ p : J × J, C p := by
    ext w
    simp only [mem_setOf_eq,mem_iUnion]
    constructor
    · intro hi
      by_contra hn
      apply hi
      intro i j hij
      by_contra hne
      apply hn
      refine ⟨(i,j),?_⟩
      change w ∈ (if i = j then ∅ else {w | w i = w j})
      simp [hne,hij]
    · rintro ⟨⟨i,j⟩,h⟩ hi
      change w ∈ (if i = j then ∅ else {w | w i = w j}) at h
      by_cases he : i = j
      · simp [he] at h
      · exact he (hi (by simpa [he] using h))
  have hC (p : J × J) : μ (C p) ≤ (Fintype.card I : ℝ≥0∞)⁻¹ := by
    by_cases h : p.1 = p.2
    · simp [C,h]
    · simpa only [C,if_neg h] using uniform_pair_collision (I := I) h
  rw [he]
  calc
    _ ≤ ∑ p, μ (C p) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _p : J × J, (Fintype.card I : ℝ≥0∞)⁻¹ := Finset.sum_le_sum fun p _ => hC p
    _ = _ := by simp [Fintype.card_prod,pow_two]

end MinimaxATE.Learnability
end HiddenProofPart16

section HiddenProofPart17
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal BigOperators

namespace MinimaxATE.Learnability

variable {I X : Type*} [Fintype I] [MeasurableSpace X] [MeasurableSingletonClass X]

noncomputable def lowerFiniteLaw {Z : Type*} [MeasurableSpace Z] (w : I → ℝ≥0∞) (e : I → Z) : Measure Z :=
  ∑ i, w i • Measure.dirac (e i)

theorem lowerFiniteLaw_map {Y : Type*} [MeasurableSpace Y]
    (w : I → ℝ≥0∞) (e : I → X) (f : X → Y) (hf : Measurable f) :
    (lowerFiniteLaw w e).map f = lowerFiniteLaw w (f ∘ e) := by
  unfold lowerFiniteLaw
  rw [Measure.map_finset_sum' hf.aemeasurable]
  simp [Measure.map_smul,Measure.map_dirac' hf]

theorem lowerFiniteLaw_univ (w : I → ℝ≥0∞) (e : I → X) :
    lowerFiniteLaw w e univ = ∑ i, w i := by
  rw [lowerFiniteLaw,Measure.finsetSum_apply]
  simp

theorem lowerFiniteLaw_singleton (w : I → ℝ≥0∞) (e : I → X) (he : Function.Injective e) (j : I) :
    lowerFiniteLaw w e {e j} = w j := by
  classical
  rw [lowerFiniteLaw,Measure.finsetSum_apply]
  refine Finset.sum_eq_single j ?_ (by simp) |>.trans ?_
  · intro i _ hi
    have H : e i ∉ ({e j} : Set X) := by
      simpa only [mem_singleton_iff,he.eq_iff] using hi
    simp [Measure.dirac_apply' _ (measurableSet_singleton _),H]
  · simp [Measure.dirac_apply' _ (measurableSet_singleton _)]

theorem lowerFiniteLaw_eq_of_singletons (ν : Measure X) [IsProbabilityMeasure ν]
    (w : I → ℝ≥0∞) (e : I → X) (he : Function.Injective e) (hm : ∑ i, w i = 1)
    (h : ∀ i, ν {e i} = w i) : ν = lowerFiniteLaw w e := by
  classical
  have hU : range e = ⋃ i, ({e i} : Set X) := by simp
  have hS : MeasurableSet (range e) := hU ▸ (MeasurableSet.iUnion fun _ => measurableSet_singleton _)
  have hrest : ν.restrict (range e) = lowerFiniteLaw w e := by
    rw [hU,Measure.restrict_iUnion,Measure.sum_fintype]
    · simp [Measure.restrict_singleton,lowerFiniteLaw,h]
    · intro i j hij
      exact Set.disjoint_singleton.mpr (he.ne hij)
    · exact fun _ => measurableSet_singleton _
  have hmass : ν (range e) = 1 := by
    rw [← Set.univ_inter (range e),← Measure.restrict_apply MeasurableSet.univ,hrest,lowerFiniteLaw_univ,hm]
  have hae : ∀ᵐ z ∂ν, z ∈ range e := by
    rw [ae_iff]
    change ν (range e)ᶜ = 0
    rw [measure_compl (μ := ν) hS (measure_ne_top ν _),hmass,measure_univ]
    exact tsub_self _
  rw [← Measure.restrict_eq_self_of_ae_mem hae,hrest]

variable [Nonempty I] [MeasurableSpace I] [MeasurableSingletonClass I]

noncomputable abbrev lowerUniformCov (v : I → X) : Measure X := (finiteUniform : Measure I).map v

instance (v : I → X) : IsProbabilityMeasure (lowerUniformCov v) :=
  Measure.isProbabilityMeasure_map (measurable_of_countable v).aemeasurable

def lowerEncode (v : I → X) (z : I × Bool × Bool) : Obs X := (v z.1,z.2.1,lowerBit z.2.2)

theorem lowerEncode_injective (v : I → X) (hv : Function.Injective v) :
    Function.Injective (lowerEncode v) := by
  rintro ⟨i,t,y⟩ ⟨i',t',y'⟩ h
  have h₀ : i = i' := hv (congrArg Prod.fst h)
  have h₁ : t = t' := congrArg (fun z : Obs X => z.2.1) h
  have h₂ : lowerBit y = lowerBit y' := congrArg (fun z : Obs X => z.2.2) h
  subst i'; subst t'
  cases y <;> cases y' <;> simp [lowerBit] at h₂ ⊢

theorem lowerObsMass_sum (p m0 m1 : ℝ) :
    ∑ t : Bool, ∑ y : Bool, lowerObsMass p m0 m1 t y = 1 := by
  simp [Fintype.sum_bool,lowerObsMass]
  ring

noncomputable def lowerEncodedWeight (v : I → X) (p m0 m1 : LowerUnitFn X) (z : I × Bool × Bool) :
    ℝ≥0∞ :=
  (Fintype.card I:ℝ≥0∞)⁻¹ *
    ENNReal.ofReal (lowerObsMass (p.val (v z.1)) (m0.val (v z.1)) (m1.val (v z.1)) z.2.1 z.2.2)

theorem lowerEncodedWeight_mass (v : I → X) (p m0 m1 : LowerUnitFn X) :
    ∑ z, lowerEncodedWeight v p m0 m1 z = 1 := by
  have hK : (Fintype.card I:ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have H (i : I) :
      ∑ t : Bool, ∑ y : Bool,
        ENNReal.ofReal (lowerObsMass (p.val (v i)) (m0.val (v i)) (m1.val (v i)) t y) = 1 := by
    have H₀ (t : Bool) : (∑ y : Bool, ENNReal.ofReal (lowerObsMass (p.val (v i))
        (m0.val (v i)) (m1.val (v i)) t y)) =
        ENNReal.ofReal (∑ y : Bool, lowerObsMass (p.val (v i)) (m0.val (v i)) (m1.val (v i)) t y) :=
      (ENNReal.ofReal_sum_of_nonneg (fun y _ => lowerObsMass_nonneg
        (p.range (v i)) (m0.range (v i)) (m1.range (v i)) t y)).symm
    simp_rw [H₀]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun t _ => Finset.sum_nonneg fun y _ => lowerObsMass_nonneg
        (p.range (v i)) (m0.range (v i)) (m1.range (v i)) t y),lowerObsMass_sum]
    norm_num
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,lowerEncodedWeight,← Finset.mul_sum,H,mul_one,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel hK (by finiteness)

theorem lowerBinaryStudy_encode_law (v : I → X) (hv : Function.Injective v) (p m0 m1 : LowerUnitFn X) :
    observedLaw (lowerBinaryStudy (lowerUniformCov v) p m0 m1) =
      lowerFiniteLaw (lowerEncodedWeight v p m0 m1) (lowerEncode v) := by
  haveI : IsProbabilityMeasure (observedLaw (lowerBinaryStudy (lowerUniformCov v) p m0 m1)) :=
    Measure.isProbabilityMeasure_map obs_measurable_ate.aemeasurable
  apply lowerFiniteLaw_eq_of_singletons _ _ _ (lowerEncode_injective v hv) (lowerEncodedWeight_mass v p m0 m1)
  rintro ⟨i,t,y⟩
  have H : lowerUniformCov v {v i} = (Fintype.card I:ℝ≥0∞)⁻¹ := by
    rw [Measure.map_apply (measurable_of_countable v) (measurableSet_singleton _),
      show v ⁻¹' {v i} = {i} by ext j; simp [hv.eq_iff],finiteUniform_singleton]
  rw [show lowerEncode v (i,t,y) = (v i,t,lowerBit y) from rfl,lowerBinaryStudy_obs_atom,H]
  rfl

end MinimaxATE.Learnability
end HiddenProofPart17

section HiddenProofPart18
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal BigOperators

namespace MinimaxATE.Learnability

variable {I J X : Type*} [Fintype I] [Nonempty I] [MeasurableSpace I] [MeasurableSingletonClass I]
  [Fintype J] [MeasurableSpace X] [MeasurableSingletonClass X]

noncomputable abbrev lowerEncodedLaw (v : I → X) (p m0 m1 : LowerUnitFn X) : Measure (I × Bool × Bool) :=
  lowerFiniteLaw (lowerEncodedWeight v p m0 m1) id

instance (v : I → X) (p m0 m1 : LowerUnitFn X) :
    IsProbabilityMeasure (lowerEncodedLaw v p m0 m1) :=
  ⟨(lowerFiniteLaw_univ _ _).trans (lowerEncodedWeight_mass v p m0 m1)⟩

noncomputable abbrev lowerEncodedSample (J : Type*) [Fintype J]
    (v : I → X) (p m0 m1 : LowerUnitFn X) : Measure (J → I × Bool × Bool) :=
  Measure.pi (fun _ : J => lowerEncodedLaw v p m0 m1)

theorem lowerEncodedLaw_first (v : I → X) (p m0 m1 : LowerUnitFn X) :
    (lowerEncodedLaw v p m0 m1).map Prod.fst = (finiteUniform : Measure I) := by
  classical
  change (lowerFiniteLaw (lowerEncodedWeight v p m0 m1) id).map Prod.fst = _
  rw [lowerFiniteLaw_map (lowerEncodedWeight v p m0 m1)
    (id : (I × Bool × Bool) → (I × Bool × Bool)) (@Prod.fst I (Bool × Bool)) measurable_fst]
  apply Measure.ext_of_singleton
  intro i
  rw [finiteUniform_singleton,lowerFiniteLaw,Measure.finsetSum_apply,Fintype.sum_prod_type]
  simp only [Function.comp_apply,id_eq,Measure.smul_apply,smul_eq_mul,Measure.dirac_apply' _ (measurableSet_singleton i)]
  change (∑ j : I, ∑ s : Bool × Bool, lowerEncodedWeight v p m0 m1 (j,s) *
     ({i} : Set I).indicator (fun _ => 1) j) = _
  rw [Finset.sum_eq_single i (fun j _ hji => by
    have Hj : j ∉ ({i}:Set I) := hji
    simp only [Set.indicator_of_notMem Hj,mul_zero,Finset.sum_const_zero]) (by simp)]
  simp only [Set.indicator_of_mem (by simp : i ∈ ({i}:Set I)),mul_one]
  rw [Fintype.sum_prod_type]
  simp only [lowerEncodedWeight,← Finset.mul_sum]
  have H (t : Bool) : (∑ y : Bool, ENNReal.ofReal (lowerObsMass (p.val (v i))
      (m0.val (v i)) (m1.val (v i)) t y)) =
      ENNReal.ofReal (∑ y : Bool, lowerObsMass (p.val (v i)) (m0.val (v i)) (m1.val (v i)) t y) :=
    (ENNReal.ofReal_sum_of_nonneg (fun y _ => lowerObsMass_nonneg
      (p.range (v i)) (m0.range (v i)) (m1.range (v i)) t y)).symm
  simp_rw [H]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun t _ => Finset.sum_nonneg fun y _ => lowerObsMass_nonneg
      (p.range (v i)) (m0.range (v i)) (m1.range (v i)) t y),lowerObsMass_sum]
  simp

theorem lowerEncodedSample_first (v : I → X) (p m0 m1 : LowerUnitFn X) :
    (lowerEncodedSample J v p m0 m1).map (fun z j => (z j).1) =
      Measure.pi (fun _ : J => (finiteUniform : Measure I)) := by
  haveI : ∀ j : J, IsProbabilityMeasure ((lowerEncodedLaw v p m0 m1).map Prod.fst) :=
    fun _ => Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  rw [Measure.pi_map_pi (fun j : J => measurable_fst.aemeasurable)]
  simp only [lowerEncodedLaw_first]

theorem lowerEncodedSample_collision (v : I → X) (p m0 m1 : LowerUnitFn X) :
    (lowerEncodedSample J v p m0 m1) {z | ¬Function.Injective (fun j => (z j).1)} ≤
      (Fintype.card J : ℝ≥0∞)^2 * (Fintype.card I : ℝ≥0∞)⁻¹ := by
  classical
  let G : Set (J → I) := {u | ¬Function.Injective u}
  have hm : Measurable (fun (z : J → I × Bool × Bool) j => (z j).1) :=
    measurable_pi_lambda _ fun j => (measurable_pi_apply j).fst
  have hG : MeasurableSet G := (Set.to_countable G).measurableSet
  have H := congrArg (fun (μ : Measure (J → I)) => μ G) (lowerEncodedSample_first (J := J) v p m0 m1)
  rw [Measure.map_apply hm hG] at H
  exact H.le.trans finiteUniform_collision_bound

theorem lowerEncodedSample_atoms (v : I → X) (p m0 m1 : LowerUnitFn X) (z : J → I × Bool × Bool) :
    lowerEncodedSample J v p m0 m1 {z} =
      ((Fintype.card I:ℝ≥0∞)⁻¹)^(Fintype.card J) *
      ENNReal.ofReal (∏ j, lowerObsMass (p.val (v (z j).1)) (m0.val (v (z j).1))
        (m1.val (v (z j).1)) (z j).2.1 (z j).2.2) := by
  rw [Measure.pi_singleton]
  have H (q : I × Bool × Bool) : lowerEncodedLaw v p m0 m1 {q} = lowerEncodedWeight v p m0 m1 q :=
    lowerFiniteLaw_singleton (lowerEncodedWeight v p m0 m1) id Function.injective_id q
  simp_rw [H,lowerEncodedWeight]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,ENNReal.ofReal_prod_of_nonneg]
  exact fun j _ => lowerObsMass_nonneg (p.range _) (m0.range _) (m1.range _) _ _

theorem lowerEncodedSample_map (v : I → X) (hv : Function.Injective v)
    (p m0 m1 : LowerUnitFn X) :
    (lowerEncodedSample J v p m0 m1).map (fun z j => lowerEncode v (z j)) =
      Measure.pi (fun _ : J => observedLaw (lowerBinaryStudy (lowerUniformCov v) p m0 m1)) := by
  have hm : Measurable (lowerEncode v) := measurable_of_countable _
  haveI : ∀ j : J, IsProbabilityMeasure ((lowerEncodedLaw v p m0 m1).map (lowerEncode v)) :=
    fun _ => Measure.isProbabilityMeasure_map hm.aemeasurable
  rw [Measure.pi_map_pi (fun _ : J => hm.aemeasurable)]
  congr 1
  funext j
  rw [lowerFiniteLaw_map _ _ _ hm,lowerBinaryStudy_encode_law v hv]
  rfl

end MinimaxATE.Learnability
end HiddenProofPart18

section HiddenProofPart19
open Set MeasureTheory

namespace MinimaxATE.Learnability

/-- Sigma algebra whose sets are invariant under a family of progressively
finer relations, once a countable exceptional set has been specified. -/
def visibleSpace {I A : Type*} (R : Set I → A → A → Prop)
    (anti : ∀ {S T a b}, S ⊆ T → R T a b → R S a b) : MeasurableSpace A where
  MeasurableSet' E := ∃ S : Set I, S.Countable ∧ ∀ a b, R S a b → (a ∈ E ↔ b ∈ E)
  measurableSet_empty := ⟨∅, countable_empty, by simp⟩
  measurableSet_compl := by
    rintro E ⟨S,hS,h⟩
    exact ⟨S,hS,fun a b hab => not_congr (h a b hab)⟩
  measurableSet_iUnion := by
    intro E hE
    choose S hS H using hE
    refine ⟨⋃ n, S n, countable_iUnion hS, fun a b hab => ?_⟩
    simp only [mem_iUnion]
    exact exists_congr fun n => H n a b (anti (subset_iUnion S n) hab)

def HiddenX := ℝ × Bool

def HiddenX.rel (S : Set ℝ) (a b : HiddenX) : Prop :=
  a = b ∨ (a.1 ∉ S ∧ b.1 ∉ S)

theorem HiddenX.rel_anti {S T : Set ℝ} {a b : HiddenX} (h : S ⊆ T) :
    HiddenX.rel T a b → HiddenX.rel S a b := by
  rintro (e|⟨ha,hb⟩)
  · exact Or.inl e
  · exact Or.inr ⟨fun H => ha (h H),fun H => hb (h H)⟩

instance : MeasurableSpace HiddenX := visibleSpace HiddenX.rel HiddenX.rel_anti

instance : MeasurableSingletonClass HiddenX where
  measurableSet_singleton a := by
    refine ⟨{a.1},countable_singleton _,fun u v huv => ?_⟩
    rcases huv with rfl|⟨hu,hv⟩
    · rfl
    · exact iff_of_false (fun h => hu (by simpa [mem_singleton_iff.mp h]))
        (fun h => hv (by simpa [mem_singleton_iff.mp h]))

def sampleRel (n : ℕ) (S : Set ℝ)
    (a b : (Fin n → Obs HiddenX) × ℝ) : Prop :=
  a.2 = b.2 ∧ ∀ i, HiddenX.rel S (a.1 i).1 (b.1 i).1 ∧ (a.1 i).2 = (b.1 i).2

theorem sampleRel_anti {n : ℕ} {S T : Set ℝ} {a b : (Fin n → Obs HiddenX) × ℝ} (h : S ⊆ T)
    (H : sampleRel n T a b) : sampleRel n S a b :=
  ⟨H.1,fun i => ⟨HiddenX.rel_anti h (H.2 i).1,(H.2 i).2⟩⟩

theorem visible_samples (n : ℕ) :
    (inferInstance : MeasurableSpace ((Fin n → Obs HiddenX) × ℝ)) ≤
      visibleSpace (sampleRel n) sampleRel_anti := by
  let V := visibleSpace (sampleRel n) sampleRel_anti
  let Z := (Fin n → Obs HiddenX) × ℝ
  change (MeasurableSpace.comap (@Prod.fst (Fin n → Obs HiddenX) ℝ) _ ⊔
    MeasurableSpace.comap (@Prod.snd (Fin n → Obs HiddenX) ℝ) _) ≤ V
  apply sup_le
  · rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    apply iSup_le
    intro i
    rw [MeasurableSpace.comap_comp]
    change MeasurableSpace.comap (fun z : Z => z.1 i) _ ≤ V
    change MeasurableSpace.comap (fun z : Z => z.1 i)
      (MeasurableSpace.comap (@Prod.fst HiddenX (Bool × ℝ)) _ ⊔
       MeasurableSpace.comap (@Prod.snd HiddenX (Bool × ℝ)) _) ≤ V
    rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp,MeasurableSpace.comap_comp]
    apply sup_le
    · intro E hE
      obtain ⟨A,hA,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hE
      obtain ⟨S,hS,H⟩ := hA
      exact ⟨S,hS,fun a b hab => H _ _ (hab.2 i).1⟩
    · intro E hE
      obtain ⟨A,_,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hE
      exact ⟨∅,countable_empty,fun a b hab => by
        change (a.1 i).2 ∈ A ↔ (b.1 i).2 ∈ A
        rw [(hab.2 i).2]⟩
  · intro E hE
    obtain ⟨A,_,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hE
    exact ⟨∅,countable_empty,fun a b hab => by
      change a.2 ∈ A ↔ b.2 ∈ A
      rw [hab.1]⟩

/-- Every measurable estimator can only distinguish covariate labels in some
countable set. This holds even with arbitrary independent real-valued seeds. -/
theorem estimator_exceptional_countable {n : ℕ} {f : (Fin n → Obs HiddenX) × ℝ → ℝ}
    (hf : Measurable f) :
    ∃ S : Set ℝ, S.Countable ∧ ∀ a b, sampleRel n S a b → f a = f b := by
  have H (q : ℚ) : MeasurableSet[visibleSpace (sampleRel n) sampleRel_anti]
      (f ⁻¹' Iio (q:ℝ)) := visible_samples n _ (hf measurableSet_Iio)
  choose S hS he using H
  refine ⟨⋃ q, S q,countable_iUnion hS,fun a b hab => ?_⟩
  apply le_antisymm <;> apply le_of_not_gt
  · intro h
    obtain ⟨q,hb,ha⟩ := exists_rat_btwn h
    exact (not_lt_of_ge ha.le) ((he q a b (sampleRel_anti (subset_iUnion S q) hab)).2 hb)
  · intro h
    obtain ⟨q,ha,hb⟩ := exists_rat_btwn h
    exact (not_lt_of_ge hb.le) ((he q a b (sampleRel_anti (subset_iUnion S q) hab)).1 ha)

end MinimaxATE.Learnability
end HiddenProofPart19

section HiddenProofPart20
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace MinimaxATE.Learnability

noncomputable def hiddenP (x : HiddenX) : ℝ := if x.2 then 2/3 else 1/3
def hiddenA (x : HiddenX) : ℝ := if x.2 then 0 else 1
noncomputable def hiddenB (x : HiddenX) : ℝ := if x.2 then 1/2 else 0
def hiddenZ (_ : HiddenX) : ℝ := 0

def hiddenPropClass : Set (HiddenX → ℝ) := {hiddenP}
def hiddenMeanClass : Set (HiddenX → ℝ) := {hiddenZ,hiddenA,hiddenB}

def hiddenPair (a : ℝ) (s : Bool) : HiddenX := (a,s)

theorem hiddenPair_inj (a : ℝ) : Function.Injective (hiddenPair a) := fun _ _ h => congrArg Prod.snd h

noncomputable def hiddenPatch (b : HiddenX) (lo hi : ℝ)
    (hl : lo ∈ Icc (0:ℝ) 1) (hh : hi ∈ Icc (0:ℝ) 1) : LowerUnitFn HiddenX := by
  classical
  exact ⟨fun x => if x = b then hi else lo,
    Measurable.ite (measurableSet_singleton b) measurable_const measurable_const,
    fun x => by split <;> assumption⟩

noncomputable def hiddenProp (a : ℝ) : LowerUnitFn HiddenX :=
  hiddenPatch (hiddenPair a true) (1/3) (2/3) (by norm_num) (by norm_num)
noncomputable def hiddenZero : LowerUnitFn HiddenX :=
  ⟨hiddenZ,measurable_const,fun _ => by norm_num [hiddenZ]⟩
noncomputable def hiddenReg (a : ℝ) (w : Bool) : LowerUnitFn HiddenX :=
  if w then hiddenPatch (hiddenPair a true) 0 (1/2) (by norm_num) (by norm_num)
  else hiddenPatch (hiddenPair a false) 0 1 (by norm_num) (by norm_num)
noncomputable def hiddenRawReg (w : Bool) : HiddenX → ℝ := if w then hiddenB else hiddenA

theorem hiddenProp_pair (a : ℝ) (s : Bool) :
    (hiddenProp a).val (hiddenPair a s) = hiddenP (hiddenPair a s) := by
  cases s <;> simp [hiddenProp,hiddenPatch,hiddenPair,hiddenP,HiddenX]
theorem hiddenReg_pair (a : ℝ) (w s : Bool) :
    (hiddenReg a w).val (hiddenPair a s) = hiddenRawReg w (hiddenPair a s) := by
  cases w <;> cases s <;> simp [hiddenReg,hiddenPatch,hiddenPair,hiddenRawReg,hiddenA,hiddenB,HiddenX]

noncomputable abbrev hiddenStudy (a : ℝ) (w : Bool) : Study HiddenX :=
  lowerBinaryStudy (lowerUniformCov (hiddenPair a)) (hiddenProp a) hiddenZero (hiddenReg a w)

theorem realizes_of_covariate_eq {X : Type*} [MeasurableSpace X] {D : Study X}
    {p m0 m1 q b0 b1 : X → ℝ} (h : Realizes D p m0 m1)
    (hp : ∀ᵐ w ∂(D : Measure (FullData X)), q w.1 = p w.1)
    (h0 : ∀ᵐ w ∂(D : Measure (FullData X)), b0 w.1 = m0 w.1)
    (h1 : ∀ᵐ w ∂(D : Measure (FullData X)), b1 w.1 = m1 w.1) :
    Realizes D q b0 b1 := by
  constructor
  · filter_upwards [h.1,hp] with w H E
    exact E.trans H
  · filter_upwards [h.2,h0,h1] with w H E0 E1
    rw [E0,E1]
    exact H

theorem hiddenStudy_at_pair (a : ℝ) (w : Bool) :
    ∀ᵐ z ∂(hiddenStudy a w : Measure (FullData HiddenX)), z.1 ∈ range (hiddenPair a) := by
  have E : (hiddenStudy a w : Measure (FullData HiddenX)).map Prod.fst =
      lowerUniformCov (hiddenPair a) := factoredStudy_covariate _ _ _
  apply ae_of_ae_map (μ := (hiddenStudy a w : Measure (FullData HiddenX))) measurable_fst.aemeasurable
  rw [E]
  have h : MeasurableSet (range (hiddenPair a)) :=
    (Set.countable_range (hiddenPair a)).measurableSet
  exact (ae_map_iff (measurable_of_countable (hiddenPair a)).aemeasurable h).2
    (Filter.Eventually.of_forall fun s => mem_range_self s)

theorem hiddenStudy_in_class (a : ℝ) (w : Bool) :
    hiddenStudy a w ∈ DClass hiddenPropClass hiddenMeanClass (1/4) := by
  have h := lowerBinaryStudy_realizes (lowerUniformCov (hiddenPair a)) (hiddenProp a) hiddenZero (hiddenReg a w)
  have he := hiddenStudy_at_pair a w
  refine ⟨lowerBinaryStudy_unit _ _ _ _,factoredStudy_unconfounded _ _ _,?_,
    hiddenP,by simp [hiddenPropClass],hiddenZ,by simp [hiddenMeanClass],
    hiddenRawReg w,by cases w <;> simp [hiddenRawReg,hiddenMeanClass],?_⟩
  · filter_upwards [h.1,he] with z H ⟨s,hs⟩
    change propensityAtX (hiddenStudy a w) z ∈ Icc (1/4:ℝ) (1-1/4)
    rw [← H,← hs,hiddenProp_pair]
    cases s <;> norm_num [hiddenP,hiddenPair]
  · apply realizes_of_covariate_eq h
    · filter_upwards [he] with z ⟨s,hs⟩
      rw [← hs,hiddenProp_pair]
    · exact Filter.Eventually.of_forall fun _ => rfl
    · filter_upwards [he] with z ⟨s,hs⟩
      rw [← hs,hiddenReg_pair]

theorem hidden_prop_bounds : ∀ p ∈ hiddenPropClass, ∀ x, p x ∈ Icc (1/4:ℝ) (1-1/4) := by
  intro p hp x
  have E : p = hiddenP := hp
  subst p
  cases h : x.2 <;> norm_num [hiddenP,h]

theorem hidden_mean_bounds : ∀ m ∈ hiddenMeanClass, ∀ x, m x ∈ Icc (0:ℝ) 1 := by
  intro m hm x
  simp only [hiddenMeanClass,mem_insert_iff,mem_singleton_iff] at hm
  rcases hm with rfl|rfl|rfl <;> cases h : x.2 <;> norm_num [hiddenZ,hiddenA,hiddenB,h]

theorem hidden_singleton_prop_cannot_shatter {κ γ : ℝ} (hκ : 0 < κ)
    {k : ℕ} (hk : 0 < k) {v : Fin k → HiddenX} :
    ¬ MutShatters hiddenPropClass hiddenMeanClass κ γ v := by
  rintro ⟨a,b,G⟩
  let i : Fin k := ⟨0,hk⟩
  obtain ⟨p,hp,m,hm,H⟩ := G (fun _ => false)
  obtain ⟨q,hq,l,hl,J⟩ := G (fun _ => true)
  have ep : p = hiddenP := hp
  have eq : q = hiddenP := hq
  have L := (H i).1
  have R := (J i).1
  simp [BartlettNN.Margin.pm,ep,eq] at L R
  linarith

theorem hidden_mutFat_finite (κ γ : ℝ) (hκ : 0 < κ) :
    mutFat hiddenPropClass hiddenMeanClass κ γ < ⊤ := by
  refine lt_of_le_of_lt ?_ (ENat.natCast_lt_top 0)
  unfold mutFat
  refine iSup_le fun k => iSup_le fun v => iSup_le fun hv => ?_
  cases k with
  | zero => simp
  | succ k => exact (hidden_singleton_prop_cannot_shatter hκ (Nat.succ_pos k) hv.2).elim

/-- The weaker topology obstruction persists even when every member of both
nuisance classes is individually measurable. -/
def hiddenMeasurablePropClass : Set (HiddenX → ℝ) :=
  range (fun a : ℝ => (hiddenProp a).val)
def hiddenMeasurableMeanClass : Set (HiddenX → ℝ) :=
  {hiddenZ} ∪ range (fun t : ℝ × Bool => (hiddenReg t.1 t.2).val)

theorem hidden_meas_prop_bounds :
    ∀ p ∈ hiddenMeasurablePropClass, ∀ x, p x ∈ Icc (1/4:ℝ) (1-1/4) := by
  rintro p ⟨a,rfl⟩ x
  classical
  by_cases hx : x = hiddenPair a true <;>
    norm_num [hiddenProp,hiddenPatch,hx]

theorem hidden_meas_mean_bounds :
    ∀ m ∈ hiddenMeasurableMeanClass, ∀ x, m x ∈ Icc (0:ℝ) 1 := by
  intro m hm
  rcases hm with hm|⟨q,rfl⟩
  · have H : m = hiddenZ := hm
    subst m
    intro x
    norm_num [hiddenZ]
  · exact (hiddenReg q.1 q.2).range

theorem hiddenStudy_in_measurable_class (a : ℝ) (w : Bool) :
    hiddenStudy a w ∈ DClass hiddenMeasurablePropClass hiddenMeasurableMeanClass (1/4) :=
  lowerBinaryStudy_in_class _ _ _ _ (mem_range_self a)
    (Or.inl rfl) (Or.inr (mem_range_self (a,w)))
    (hidden_meas_prop_bounds _ (mem_range_self a))

theorem hidden_meas_dim_at_most_one (κ γ : ℝ) (hκ : 0 < κ) :
    mutFat hiddenMeasurablePropClass hiddenMeasurableMeanClass κ γ ≤ (1:ℕ∞) := by
  unfold mutFat
  refine iSup_le fun k => iSup_le fun v => iSup_le fun hv => ?_
  by_cases hk : k ≤ 1
  · exact_mod_cast hk
  · exfalso
    obtain ⟨a,b,G⟩ := hv.2
    obtain ⟨p,⟨q,rfl⟩,m,hm,L⟩ := G (fun _ => false)
    obtain ⟨p,⟨r,rfl⟩,m,hm,R⟩ := G (fun _ => true)
    classical
    have H (i : Fin k) : v i = hiddenPair r true := by
      by_contra he
      have l := (L i).1
      have h := (R i).1
      have hP : (1/3:ℝ) ≤ (hiddenProp q).val (v i) := by
        by_cases hx : v i = hiddenPair q true <;> norm_num [hiddenProp,hiddenPatch,hx]
      simp [BartlettNN.Margin.pm] at l h
      rw [show (hiddenProp r).val (v i) = 1/3 by simp [hiddenProp,hiddenPatch,he]] at h
      linarith
    have E : (⟨0,by omega⟩ : Fin k) = ⟨1,by omega⟩ := hv.1 ((H _).trans (H _).symm)
    exact (by decide : (0:ℕ) ≠ 1) (congrArg Fin.val E)

theorem hidden_measurable_classes :
    (∀ p ∈ hiddenMeasurablePropClass, Measurable p) ∧
    (∀ m ∈ hiddenMeasurableMeanClass, Measurable m) := by
  constructor
  · rintro p ⟨a,rfl⟩
    exact (hiddenProp a).measurable
  · intro m hm
    rcases hm with hm|⟨q,rfl⟩
    · have h : m = hiddenZ := hm
      subst m
      exact measurable_const
    · exact (hiddenReg q.1 q.2).measurable

end MinimaxATE.Learnability
end HiddenProofPart20

section HiddenProofPart21
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal BigOperators

namespace MinimaxATE.Learnability

theorem hiddenMarginal (a : ℝ) :
    (lowerEncodedLaw (hiddenPair a) (hiddenProp a) hiddenZero (hiddenReg a false)).map Prod.snd =
    (lowerEncodedLaw (hiddenPair a) (hiddenProp a) hiddenZero (hiddenReg a true)).map Prod.snd := by
  classical
  let W (b : Bool) := lowerEncodedWeight (hiddenPair a) (hiddenProp a) hiddenZero (hiddenReg a b)
  change (lowerFiniteLaw (W false) id).map Prod.snd = (lowerFiniteLaw (W true) id).map Prod.snd
  rw [lowerFiniteLaw_map _ _ _ measurable_snd,lowerFiniteLaw_map _ _ _ measurable_snd]
  apply Measure.ext_of_singleton
  rintro ⟨t,y⟩
  simp only [lowerFiniteLaw,Measure.finsetSum_apply,Fintype.sum_prod_type,Function.comp_apply,id_eq,
    Measure.smul_apply,smul_eq_mul,Measure.dirac_apply' _ (measurableSet_singleton _)]
  cases t <;> cases y <;>
    norm_num [Fintype.sum_bool,W,lowerEncodedWeight,lowerObsMass,lowerBitMass,hiddenProp_pair,
      hiddenReg_pair,hiddenP,hiddenZero,hiddenZ,hiddenRawReg,hiddenA,hiddenB,
      Set.indicator,ENNReal.ofReal_mul,ENNReal.ofReal_div_of_pos] <;>
    norm_num [hiddenPair,ENNReal.ofReal_mul,ENNReal.ofReal_div_of_pos] <;> rw [div_eq_mul_inv, two_mul, mul_add]

theorem hiddenEffect (a : ℝ) (w : Bool) :
    ate (hiddenStudy a w) = if w then 1/4 else 1/2 := by
  rw [lowerBinaryStudy_ate]
  change ∫ x, (hiddenReg a w).val x - hiddenZ x ∂(lowerUniformCov (hiddenPair a)) = _
  simp only [hiddenZ,sub_zero]
  rw [integral_map (measurable_of_countable (hiddenPair a)).aemeasurable
    (f := (hiddenReg a w).val) (hiddenReg a w).measurable.aestronglyMeasurable]
  simp_rw [hiddenReg_pair]
  let F : Bool → ℝ := fun s => hiddenRawReg w (hiddenPair a s)
  change ∫ s, F s ∂(finiteUniform : Measure Bool) = _
  have E : (finiteUniform : Measure Bool) =
      (2:ℝ≥0∞)⁻¹ • Measure.dirac false + (2:ℝ≥0∞)⁻¹ • Measure.dirac true := by
    apply Measure.ext_of_singleton
    intro b
    cases b <;> simp [finiteUniform_singleton,Measure.dirac_apply',measurableSet_singleton]
  rw [E, integral_add_measure]
  · rw [integral_smul_measure,integral_smul_measure,integral_dirac,integral_dirac]
    cases w <;> norm_num [F,hiddenRawReg,hiddenA,hiddenB,hiddenPair,ENNReal.toReal_inv,smul_eq_mul]
  · exact (integrable_dirac (by simp)).smul_measure (by finiteness)
  · exact (integrable_dirac (by simp)).smul_measure (by finiteness)

end MinimaxATE.Learnability
end HiddenProofPart21

section HiddenProofPart22
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace MinimaxATE.Learnability

theorem not_learnable_with_hidden_models {P M : Set (HiddenX → ℝ)}
    (hclass : ∀ a w, hiddenStudy a w ∈ DClass P M (1/4)) :
    ¬ Learnable P M (1/4) := by
  intro H
  have HL := H (1/16) (1/4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have he : ∃ n, SampleSuffices P M (1/4) (1/16) (1/4) n := by
    by_contra hn
    have H' : (⊤:ℕ∞) ≤ NATE (1/16) (1/4) P M (1/4) := by
      unfold NATE
      exact le_iInf fun n => le_iInf fun hs => (hn ⟨n,hs⟩).elim
    exact (not_lt_of_ge H') HL
  obtain ⟨n,f,hf,herr⟩ := he
  obtain ⟨S,hS,hfS⟩ := estimator_exceptional_countable hf
  obtain ⟨a,ha⟩ : ∃ a : ℝ, a ∉ S := by
    by_contra! h
    exact not_countable_univ (hS.mono (fun x _ => h x))
  let Q := Bool × Bool × Bool
  let R := Bool × Bool
  let L (w : Bool) : Measure Q :=
    lowerEncodedLaw (hiddenPair a) (hiddenProp a) hiddenZero (hiddenReg a w)
  let μ : Measure ℝ := volume.restrict (Icc 0 1)
  letI : IsProbabilityMeasure μ := ⟨by simp [μ,Real.volume_Icc]⟩
  letI (w : Bool) : IsProbabilityMeasure (L w) := by
    change IsProbabilityMeasure (lowerEncodedLaw (hiddenPair a) (hiddenProp a) hiddenZero (hiddenReg a w))
    infer_instance
  let H₀ (w : Bool) : Measure ((Fin n → Q) × ℝ) :=
    (Measure.pi fun _ : Fin n => L w).prod μ
  let A (z : (Fin n → Q) × ℝ) : (Fin n → Obs HiddenX) × ℝ :=
    (fun j => lowerEncode (hiddenPair a) (z.1 j), z.2)
  let B (z : (Fin n → Q) × ℝ) : (Fin n → R) × ℝ :=
    (fun j => (z.1 j).2, z.2)
  let C (z : (Fin n → R) × ℝ) : (Fin n → Obs HiddenX) × ℝ :=
    (fun j => (hiddenPair a false,(z.1 j).1,lowerBit (z.1 j).2), z.2)
  have hA0 : Measurable (fun (x : Fin n → Q) j => lowerEncode (hiddenPair a) (x j)) :=
    measurable_of_countable _
  have hB0 : Measurable (fun (x : Fin n → Q) j => (x j).2) := measurable_of_countable _
  have hC0 : Measurable (fun (x : Fin n → R) j =>
      (hiddenPair a false,(x j).1,lowerBit (x j).2) : (Fin n → R) → Fin n → Obs HiddenX) :=
    measurable_of_countable _
  have hA : Measurable A := (hA0.comp measurable_fst).prodMk measurable_snd
  have hB : Measurable B := (hB0.comp measurable_fst).prodMk measurable_snd
  have hC : Measurable C := (hC0.comp measurable_fst).prodMk measurable_snd
  have hAf (w : Bool) : (H₀ w).map A = sampleLaw (hiddenStudy a w) n := by
    have h := lowerEncodedSample_map (J := Fin n) (hiddenPair a) (hiddenPair_inj a)
      (hiddenProp a) hiddenZero (hiddenReg a w)
    change ((Measure.pi fun _ : Fin n => L w).prod μ).map
      (Prod.map (fun x j => lowerEncode (hiddenPair a) (x j)) id) = _
    rw [← Measure.map_prod_map _ _ hA0 measurable_id, Measure.map_id, h]
    rfl
  have hBf (w : Bool) : (H₀ w).map B = (Measure.pi fun _ : Fin n => (L w).map Prod.snd).prod μ := by
    change ((Measure.pi fun _ : Fin n => L w).prod μ).map
      (Prod.map (fun x j => (x j).2) id) = _
    rw [← Measure.map_prod_map _ _ hB0 measurable_id, Measure.map_id,
      Measure.pi_map_pi (fun _ : Fin n => measurable_snd.aemeasurable)]
  have heq : (H₀ false).map B = (H₀ true).map B := by rw [hBf,hBf,hiddenMarginal a]
  have hconf (z : (Fin n → Q) × ℝ) : f (A z) = f (C (B z)) := by
    apply hfS
    exact ⟨rfl,fun _ => ⟨Or.inr ⟨ha,ha⟩,rfl⟩⟩
  let M := (H₀ false).map B
  letI : IsProbabilityMeasure M := by
    letI : IsProbabilityMeasure (H₀ false) := by dsimp [H₀]; infer_instance
    exact Measure.isProbabilityMeasure_map hB.aemeasurable
  let G (w : Bool) : Set ((Fin n → R) × ℝ) := {z | |f (C z) - ate (hiddenStudy a w)| ≤ 1/16}
  have hG (w : Bool) : MeasurableSet (G w) :=
    measurableSet_le (continuous_abs.measurable.comp ((hf.comp hC).sub_const _)) measurable_const
  have EqQuarter : ENNReal.ofReal (1/4:ℝ) = (1/4:ℝ≥0∞) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 4)]
    norm_num
  have hErr' (w : Bool) : M (G w)ᶜ ≤ 1/4 := by
    have hm : M = (H₀ w).map B := by cases w; rfl; exact heq
    have hfE : MeasurableSet {z | (1/16:ℝ) < |f z - ate (hiddenStudy a w)|} :=
      measurableSet_lt measurable_const (continuous_abs.measurable.comp (hf.sub_const _))
    have SE : B ⁻¹' (G w)ᶜ = A ⁻¹' {z | (1/16:ℝ) < |f z - ate (hiddenStudy a w)|} := by
      ext z
      simp only [G,mem_preimage,mem_compl_iff,mem_setOf_eq,not_le,hconf]
    rw [hm,Measure.map_apply hB (hG w).compl,SE,← Measure.map_apply hA hfE,hAf]
    have h := herr _ (hclass a w)
    rwa [failureProb,EqQuarter] at h
  have hd : G false ⊆ (G true)ᶜ := by
    intro z hf0 hf1
    change |f (C z) - ate (hiddenStudy a false)| ≤ 1/16 at hf0
    change |f (C z) - ate (hiddenStudy a true)| ≤ 1/16 at hf1
    rw [hiddenEffect] at hf0 hf1
    have h0 := (abs_le.mp hf0).1
    have h1 := (abs_le.mp hf1).2
    norm_num at h0 h1
    linarith
  have htotal : (1:ℝ≥0∞) ≤ M (G false) + M (G false)ᶜ := by
    have h := measure_union_le (μ := M) (G false) (G false)ᶜ
    rwa [union_compl_self,measure_univ] at h
  have hlt : (1/4 + 1/4 : ℝ≥0∞) < 1 := by
    rw [← EqQuarter,← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    exact ENNReal.ofReal_lt_one.mpr (by norm_num)
  apply (not_le_of_gt hlt)
  exact htotal.trans (add_le_add ((measure_mono hd).trans (hErr' true)) (hErr' false))

theorem hidden_singleton_exact_disproof
    (H : ∀ {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X]
      (c : ℝ), 0 < c → c < 1 / 2 →
      ∀ P M : Set (X → ℝ),
      (∀ p ∈ P, ∀ x, p x ∈ Icc c (1-c)) →
      (∀ m ∈ M, ∀ x, m x ∈ Icc (0:ℝ) 1) →
      (Learnable P M c ↔ ∀ κ γ : ℝ, 0 < κ → 0 < γ → mutFat P M κ γ < ⊤)) :
    False :=
  not_learnable_with_hidden_models hiddenStudy_in_class ((H (X := HiddenX) (1/4) (by norm_num) (by norm_num)
    hiddenPropClass hiddenMeanClass hidden_prop_bounds hidden_mean_bounds).mpr
    (fun κ γ hκ _ => hidden_mutFat_finite κ γ hκ))

theorem hidden_measurable_counterexample :
    (∀ κ γ : ℝ, 0 < κ → 0 < γ →
      mutFat hiddenMeasurablePropClass hiddenMeasurableMeanClass κ γ < ⊤) ∧
    ¬ Learnable hiddenMeasurablePropClass hiddenMeasurableMeanClass (1/4) :=
  ⟨fun κ γ hκ _ => (hidden_meas_dim_at_most_one κ γ hκ).trans_lt (ENat.natCast_lt_top 1),
    not_learnable_with_hidden_models hiddenStudy_in_measurable_class⟩

end MinimaxATE.Learnability
end HiddenProofPart22



open Set MeasureTheory
open scoped ENNReal NNReal

namespace MinimaxATE.Learnability

theorem regularity_needed_for_ate_upper_rate :
    ¬ (∀ (c : ℝ), 0 < c → c < 1 / 2 →
    ∃ C c₁ c₂ : ℝ, 0 < C ∧ 0 < c₁ ∧ 0 < c₂ ∧
    ∀ (X : Type) [MeasurableSpace X] (P M : Set (X → ℝ)),
      (∀ p ∈ P, ∀ x, p x ∈ Set.Icc c (1 - c)) → (∀ m ∈ M, ∀ x, m x ∈ Set.Icc (0 : ℝ) 1) →
    ∀ (ε δ : ℝ), 0 < ε → ε < 1 → 0 < δ → δ < 1 →
      ((NATE ε δ P M c : ℕ∞) : ENNReal) ≤
        ENNReal.ofReal C *
          (ENNReal.ofReal (Real.log (2 / δ) / ε ^ 2) +
            ENNReal.ofReal (Real.log (2 / ε) ^ 3) *
              min ((mutFat P M (c₁ * ε) (c₁ * ε) : ENNReal) / ENNReal.ofReal (ε ^ 2))
                (NDR ε c₂ P M))) := by
  intro H
  obtain ⟨C,c₁,c₂,_,hc₁,_,bound⟩ := H (1/4) (by norm_num) (by norm_num)
  apply hidden_measurable_counterexample.2
  intro ε δ he he1 hδ hδ1
  have B := bound HiddenX hiddenMeasurablePropClass hiddenMeasurableMeanClass
    hidden_meas_prop_bounds hidden_meas_mean_bounds ε δ he he1 hδ hδ1
  have hD : ((mutFat hiddenMeasurablePropClass hiddenMeasurableMeanClass (c₁*ε) (c₁*ε):ℕ∞):ℝ≥0∞) ≤ 1 := by
    exact_mod_cast hidden_meas_dim_at_most_one (c₁*ε) (c₁*ε) (mul_pos hc₁ he)
  have he2 : ENNReal.ofReal (ε^2) ≠ 0 := (ENNReal.ofReal_pos.mpr (sq_pos_of_pos he)).ne'
  have hf : min (((mutFat hiddenMeasurablePropClass hiddenMeasurableMeanClass (c₁*ε) (c₁*ε):ℕ∞):ℝ≥0∞) /
        ENNReal.ofReal (ε^2)) (NDR ε c₂ hiddenMeasurablePropClass hiddenMeasurableMeanClass) < ⊤ := by
    apply lt_of_le_of_lt (min_le_left _ _)
    exact ENNReal.div_lt_top (hD.trans_lt (by simp)).ne he2
  have H := B.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf⟩))
  by_contra! h
  have ht : NATE ε δ hiddenMeasurablePropClass hiddenMeasurableMeanClass (1/4) = ⊤ := top_le_iff.mp h
  rw [ht] at H
  exact (not_lt_of_ge (by simp)) H

#print axioms regularity_needed_for_ate_upper_rate
end MinimaxATE.Learnability

open MinimaxATE.Learnability MeasureTheory
open scoped ENNReal NNReal

theorem solution :
    ¬ (∀ (c : ℝ), 0 < c → c < 1 / 2 →
    ∃ C c₁ c₂ : ℝ, 0 < C ∧ 0 < c₁ ∧ 0 < c₂ ∧
    ∀ (X : Type) [MeasurableSpace X] (P M : Set (X → ℝ)),
      (∀ p ∈ P, ∀ x, p x ∈ Set.Icc c (1 - c)) → (∀ m ∈ M, ∀ x, m x ∈ Set.Icc (0 : ℝ) 1) →
    ∀ (ε δ : ℝ), 0 < ε → ε < 1 → 0 < δ → δ < 1 →
      ((NATE ε δ P M c : ℕ∞) : ENNReal) ≤
        ENNReal.ofReal C *
          (ENNReal.ofReal (Real.log (2 / δ) / ε ^ 2) +
            ENNReal.ofReal (Real.log (2 / ε) ^ 3) *
              min ((mutFat P M (c₁ * ε) (c₁ * ε) : ENNReal) / ENNReal.ofReal (ε ^ 2))
                (NDR ε c₂ P M))) := regularity_needed_for_ate_upper_rate
#print axioms solution
