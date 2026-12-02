-- Prove2me | solution 1 for DPCutRelease.Main.lemma_8
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:27:00.881489+00:00
-- url     : https://prove2.me/submissions/3190c9b9-c5bc-45d8-bd6f-d8594c0e2f47

import Mathlib
import Definitions.hex_36.hex_99.Def_DPCutRelease_Main_EdgeDP
import Definitions.hex_3d.hex_24.Def_DPCutRelease_Main_Adaptive

open MeasureTheory ProbabilityTheory Set

namespace DPCutRelease.Main.Dev.L8

-- Half, half_lintegral, min_add_le, half_comp: adapted from the NodeStableProj solution
-- Solutions/NodeStableProj/Compose.lean (another solver of this platform).
def Half {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω) (ε δ : ℝ) : Prop :=
  ∀ O : Set Ω, MeasurableSet O → P O ≤ ENNReal.ofReal (Real.exp ε) * Q O + ENNReal.ofReal δ

lemma half_lintegral {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω) [IsProbabilityMeasure P]
    (ε δ : ℝ) (hδ : 0 ≤ δ) (hH : Half P Q ε δ) (h : Ω → ENNReal) (hm : Measurable h)
    (h1 : ∀ x, h x ≤ 1) :
    ∫⁻ x, h x ∂P ≤ ENNReal.ofReal (Real.exp ε) * ∫⁻ x, h x ∂Q + ENNReal.ofReal δ := by
  set hr : Ω → ℝ := fun x => (h x).toReal with hhr
  have hne : ∀ x, h x ≠ ⊤ := fun x => ne_top_of_le_ne_top ENNReal.one_ne_top (h1 x)
  have hrh : ∀ x, ENNReal.ofReal (hr x) = h x := fun x => ENNReal.ofReal_toReal (hne x)
  have hrm : Measurable hr := hm.ennreal_toReal
  have hnn : ∀ x, 0 ≤ hr x := fun x => ENNReal.toReal_nonneg
  have hle : ∀ x, hr x ≤ 1 := fun x => by
    have := ENNReal.toReal_mono ENNReal.one_ne_top (h1 x); simpa [hhr] using this
  have e1 : ∀ μ : Measure Ω, ∫⁻ x, h x ∂μ = ∫⁻ t in Ioi (0:ℝ), μ {a | t < hr a} := by
    intro μ
    rw [← lintegral_eq_lintegral_meas_lt μ (Filter.Eventually.of_forall hnn) hrm.aemeasurable]
    exact lintegral_congr fun x => (hrh x).symm
  rw [e1 P, e1 Q, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hmeasS : ∀ t : ℝ, MeasurableSet {a | t < hr a} := fun t => measurableSet_lt measurable_const hrm
  calc ∫⁻ t in Ioi (0:ℝ), P {a | t < hr a}
      ≤ ∫⁻ t in Ioi (0:ℝ), (ENNReal.ofReal (Real.exp ε) * Q {a | t < hr a} +
          (Iio (1:ℝ)).indicator (fun _ => ENNReal.ofReal δ) t) := by
        apply lintegral_mono
        intro t
        by_cases ht : t < 1
        · simp only [indicator_of_mem (show t ∈ Iio (1:ℝ) from ht)]
          exact hH _ (hmeasS t)
        · have : {a | t < hr a} = ∅ := by
            ext a; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_lt]
            exact (hle a).trans (not_lt.mp ht)
          simp [this]
    _ = _ := by
        rw [lintegral_add_right _ (measurable_const.indicator measurableSet_Iio)]
        congr 1
        rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
        simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter]
        have : Iio (1:ℝ) ∩ Ioi 0 = Ioo 0 1 := by ext; simp [and_comm]
        rw [this, Real.volume_Ioo]; simp

lemma min_add_le (x d : ENNReal) : min 1 (x + d) ≤ min 1 x + d := by
  by_cases hx : 1 ≤ x
  · rw [min_eq_left hx]; exact (min_le_left _ _).trans le_self_add
  · push_neg at hx
    rw [min_eq_right hx.le]; exact min_le_right _ _

lemma half_comp {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ μ' : Measure A) [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (κ κ' : Kernel A B) [IsMarkovKernel κ] [IsMarkovKernel κ']
    (ε₁ δ₁ ε₂ δ₂ : ℝ) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (h₁ : Half μ μ' ε₁ δ₁) (h₂ : ∀ a, Half (κ a) (κ' a) ε₂ δ₂) :
    Half (μ ⊗ₘ κ) (μ' ⊗ₘ κ') (ε₁ + ε₂) (δ₁ + δ₂) := by
  intro O hO
  rw [Measure.compProd_apply hO, Measure.compProd_apply hO]
  set f : A → ENNReal := fun a => κ' a (Prod.mk a ⁻¹' O) with hfdef
  have hf : Measurable f := Kernel.measurable_kernel_prodMk_left hO
  set h : A → ENNReal := fun a => min 1 (ENNReal.ofReal (Real.exp ε₂) * f a) with hhdef
  have hm : Measurable h := measurable_const.min (hf.const_mul _)
  have h1 : ∀ a, h a ≤ 1 := fun a => min_le_left _ _
  have hA : ∀ a, κ a (Prod.mk a ⁻¹' O) ≤ h a + ENNReal.ofReal δ₂ := by
    intro a
    have e1 := h₂ a (Prod.mk a ⁻¹' O) (measurable_prodMk_left hO)
    have e2 : κ a (Prod.mk a ⁻¹' O) ≤ 1 := prob_le_one
    exact (le_min e2 e1).trans (min_add_le _ _)
  calc ∫⁻ a, κ a (Prod.mk a ⁻¹' O) ∂μ ≤ ∫⁻ a, (h a + ENNReal.ofReal δ₂) ∂μ := lintegral_mono hA
    _ = ∫⁻ a, h a ∂μ + ENNReal.ofReal δ₂ := by
        rw [lintegral_add_right _ measurable_const]; simp
    _ ≤ (ENNReal.ofReal (Real.exp ε₁) * ∫⁻ a, h a ∂μ' + ENNReal.ofReal δ₁) + ENNReal.ofReal δ₂ := by
        gcongr; exact half_lintegral μ μ' ε₁ δ₁ hδ₁ h₁ h hm h1
    _ ≤ (ENNReal.ofReal (Real.exp ε₁) * (ENNReal.ofReal (Real.exp ε₂) * ∫⁻ a, f a ∂μ') +
          ENNReal.ofReal δ₁) + ENNReal.ofReal δ₂ := by
        gcongr
        calc ∫⁻ a, h a ∂μ' ≤ ∫⁻ a, ENNReal.ofReal (Real.exp ε₂) * f a ∂μ' :=
              lintegral_mono fun a => min_le_right _ _
          _ = _ := lintegral_const_mul _ hf
    _ = ENNReal.ofReal (Real.exp (ε₁ + ε₂)) * ∫⁻ a, f a ∂μ' + ENNReal.ofReal (δ₁ + δ₂) := by
        rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_add hδ₁ hδ₂, mul_assoc,
          add_assoc]

lemma measurable_snoc_dev {Y : Type*} [MeasurableSpace Y] (k : ℕ) :
    Measurable (fun q : (Fin k → Y) × Y => Fin.snoc (α := fun _ => Y) q.1 q.2) := by
  refine measurable_pi_iff.mpr fun i => ?_
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa using measurable_snd
  · have : (fun q : (Fin k → Y) × Y => Fin.snoc (α := fun _ => Y) q.1 q.2 (Fin.castSucc j)) =
        fun q => q.1 j := by funext q; simp
    rw [this]
    exact (measurable_pi_apply j).comp measurable_fst

instance transcriptLaw_prob {Y : Type*} [MeasurableSpace Y]
    (κ : (i : ℕ) → Kernel (Fin i → Y) Y) [∀ i, IsMarkovKernel (κ i)] (k : ℕ) :
    IsProbabilityMeasure (transcriptLaw κ k) := by
  induction k with
  | zero => simp only [transcriptLaw]; infer_instance
  | succ k ih =>
    simp only [transcriptLaw]
    haveI := ih
    refine ⟨?_⟩
    rw [Measure.map_apply _ MeasurableSet.univ]
    · simp
    · exact measurable_snoc_dev k

lemma half_of_edgeDP {n : ℕ} {O : Type*} [MeasurableSpace O] (M : EdgeVec n → Measure O)
    [∀ w, IsProbabilityMeasure (M w)] {ε δ : ℝ} (h : IsEdgeDP M ε δ)
    {w w' : EdgeVec n} (hadj : Adjacent w w') : 0 ≤ δ ∧ Half (M w) (M w') ε δ := by
  have hδ : 0 ≤ δ := by
    have := h 0 0 ⟨fun _ => le_refl _, fun _ => le_refl _, by simp [l1]⟩ ∅ MeasurableSet.empty
    simpa using this
  refine ⟨hδ, fun A hA => ?_⟩
  have := h w w' hadj A hA
  have h1 : (M w A) = ENNReal.ofReal (M w A).toReal := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  rw [h1]
  calc ENNReal.ofReal (M w A).toReal ≤ ENNReal.ofReal (Real.exp ε * (M w' A).toReal + δ) :=
        ENNReal.ofReal_le_ofReal this
    _ = ENNReal.ofReal (Real.exp ε) * M w' A + ENNReal.ofReal δ := by
        rw [ENNReal.ofReal_add (by positivity) hδ, ENNReal.ofReal_mul (Real.exp_pos _).le,
          ENNReal.ofReal_toReal (measure_ne_top _ _)]

lemma half_map {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] (P Q : Measure Ω) {f : Ω → Ω'}
    (hf : Measurable f) {ε δ : ℝ} (h : Half P Q ε δ) : Half (P.map f) (Q.map f) ε δ := by
  intro O hO
  rw [Measure.map_apply hf hO, Measure.map_apply hf hO]
  exact h _ (hf hO)

theorem chk_lemma_8 {n : ℕ} {Y : Type*} [MeasurableSpace Y] (k : ℕ)
    (κ : EdgeVec n → (i : ℕ) → Kernel (Fin i → Y) Y) [∀ w i, IsMarkovKernel (κ w i)]
    (ε δ : ℕ → ℝ)
    (hDP : ∀ i < k, ∀ y : Fin i → Y, IsEdgeDP (fun w => κ w i y) (ε i) (δ i)) :
    IsEdgeDP (fun w => transcriptLaw (κ w) k) (∑ i ∈ Finset.range k, ε i)
      (∑ i ∈ Finset.range k, δ i) := by
  have hne : ∀ i, Nonempty (Fin i → Y) := fun i =>
    Measure.nonempty_of_neZero (transcriptLaw (κ 0) i)
  have hδ : ∀ i < k, 0 ≤ δ i := fun i hi => by
    obtain ⟨y⟩ := hne i
    exact (half_of_edgeDP (fun w => κ w i y) (hDP i hi y)
      (w := 0) (w' := 0) ⟨fun _ => le_refl _, fun _ => le_refl _, by simp [l1]⟩).1
  have key : ∀ m ≤ k, ∀ w w' : EdgeVec n, Adjacent w w' →
      Half (transcriptLaw (κ w) m) (transcriptLaw (κ w') m)
        (∑ i ∈ Finset.range m, ε i) (∑ i ∈ Finset.range m, δ i) := by
    intro m
    induction m with
    | zero =>
      intro _ w w' _
      intro O hO
      simp [transcriptLaw]
    | succ m ih =>
      intro hm w w' hadj
      have ih' := ih (Nat.le_of_succ_le hm) w w' hadj
      simp only [transcriptLaw, Finset.sum_range_succ]
      refine half_map _ _ (measurable_snoc_dev m) ?_
      refine half_comp _ _ (κ w m) (κ w' m) _ _ _ _
        (Finset.sum_nonneg fun i hi => hδ i (lt_of_lt_of_le (Finset.mem_range.mp hi) (Nat.le_of_succ_le hm)))
        (hδ m (Nat.lt_of_succ_le hm)) ih' ?_
      intro a
      exact (half_of_edgeDP (fun w => κ w m a) (hDP m (Nat.lt_of_succ_le hm) a) hadj).2
  intro w w' hadj A hA
  have hh := key k le_rfl w w' hadj A hA
  have hS : 0 ≤ ∑ i ∈ Finset.range k, δ i :=
    Finset.sum_nonneg fun i hi => hδ i (Finset.mem_range.mp hi)
  have hfin : ENNReal.ofReal (Real.exp (∑ i ∈ Finset.range k, ε i)) * transcriptLaw (κ w') k A +
      ENNReal.ofReal (∑ i ∈ Finset.range k, δ i) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _),
      ENNReal.ofReal_ne_top⟩
  have := ENNReal.toReal_mono hfin hh
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
    ENNReal.ofReal_ne_top, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.toReal_ofReal hS] at this
  exact this

end DPCutRelease.Main.Dev.L8
theorem solution : type_of% @DPCutRelease.Main.Dev.L8.chk_lemma_8 := @DPCutRelease.Main.Dev.L8.chk_lemma_8
