-- Prove2me | solution 1 for StochOptCoupling.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T02:05:41.723611+00:00
-- url     : https://prove2.me/submissions/f5cf9c1a-dcc3-4de8-a4dd-2a5ebb7c1aba

import Mathlib
import Definitions.hex_a4.hex_b8.Def_StochOptCoupling_Primitives
import Definitions.hex_eb.hex_bc.Def_StochOptCoupling_TestCone
import Definitions.hex_68.hex_62.Def_StochOptCoupling_StochOpt
import Definitions.hex_3b.hex_bf.Def_StochOptCoupling_BlackwellPairs


open MeasureTheory Filter Topology TopologicalSpace
open scoped Pointwise

namespace StochOptCoupling

section
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

lemma IsTestCone.measurable_of_mem [PseudoMetrizableSpace X] [OpensMeasurableSpace X]
    {C : Set (X → ℝ)} (hC : IsTestCone C) {g : X → ℝ} (hg : g ∈ C) : Measurable g := by
  obtain ⟨u, hu, -, hlim⟩ := hC.approx_above g hg
  exact measurable_of_tendsto_metrizable (fun n => (hu n).2.measurable) (tendsto_pi_nhds.2 hlim)

lemma IsTestCone.integrable_of_mem [PseudoMetrizableSpace X] [OpensMeasurableSpace X]
    {C : Set (X → ℝ)} (hC : IsTestCone C) {g : X → ℝ} (hg : g ∈ C) (μ : Measure X)
    [IsFiniteMeasure μ] : Integrable g μ := by
  obtain ⟨B, hB⟩ := (hC.bddUSC g hg).2
  exact Integrable.of_bound (hC.measurable_of_mem hg).aestronglyMeasurable B
    (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hB x)

lemma integrable_of_continuous [CompactSpace X] [OpensMeasurableSpace X] {f : X → ℝ}
    (hf : Continuous f) (μ : Measure X) [IsFiniteMeasure μ] : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- The integral of a member of a test cone is the limit of the integrals of its continuous
approximations from above. -/
lemma IsTestCone.tendsto_integral_approx [CompactSpace X] [PseudoMetrizableSpace X]
    [OpensMeasurableSpace X]
    {C : Set (X → ℝ)} (hC : IsTestCone C) {g : X → ℝ} (hg : g ∈ C) {u : ℕ → X → ℝ}
    (hu : ∀ n, u n ∈ C ∧ Continuous (u n)) (hanti : Antitone u)
    (hlim : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (g x))) (μ : Measure X) [IsFiniteMeasure μ] :
    Tendsto (fun n => ∫ x, u n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) := by
  obtain ⟨B, hB⟩ := (hC.bddUSC g hg).2
  obtain ⟨B0, hB0⟩ := (isCompact_univ.image (hu 0).2.abs).isBounded.bddAbove
  refine tendsto_integral_of_dominated_convergence (fun _ => B0 + B)
    (fun n => (hu n).2.aestronglyMeasurable) (integrable_const _) (fun n => ?_)
    (Eventually.of_forall hlim)
  refine Eventually.of_forall fun x => ?_
  have h1 : g x ≤ u n x := Antitone.le_of_tendsto (fun a b hab => hanti hab x) (hlim x) n
  have h2 : u n x ≤ u 0 x := hanti (Nat.zero_le n) x
  have h3 : |u 0 x| ≤ B0 := hB0 ⟨x, Set.mem_univ _, rfl⟩
  have h4 := hB x
  rw [abs_le] at h3 h4
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]

/-- To check `ν ⪯_C μ` it suffices to test continuous members of `C`. -/
lemma stochLE_of_continuous [CompactSpace X] [PseudoMetrizableSpace X] [OpensMeasurableSpace X]
    {C : Set (X → ℝ)} (hC : IsTestCone C) {ν μ : Measure X} [IsFiniteMeasure ν]
    [IsFiniteMeasure μ] (h : ∀ g ∈ C, Continuous g → ∫ x, g x ∂ν ≤ ∫ x, g x ∂μ) :
    StochLE C ν μ := by
  intro g hg
  obtain ⟨u, hu, hanti, hlim⟩ := hC.approx_above g hg
  exact le_of_tendsto_of_tendsto' (hC.tendsto_integral_approx hg hu hanti hlim ν)
    (hC.tendsto_integral_approx hg hu hanti hlim μ) fun n => h _ (hu n).1 (hu n).2

end

/-- Generic: an infimum of a family of feasible values is sublinear. -/
lemma sInf_sublinear {E : Type*} [AddCommGroup E] [Module ℝ E] (S : E → Set ℝ)
    (hne : ∀ F, (S F).Nonempty) (hbdd : ∀ F, BddBelow (S F))
    (hadd : ∀ F G a b, a ∈ S F → b ∈ S G → a + b ∈ S (F + G))
    (hsmul : ∀ c : ℝ, 0 < c → ∀ F a, a ∈ S F → c * a ∈ S (c • F))
    (hsmul' : ∀ c : ℝ, 0 < c → ∀ F a, a ∈ S (c • F) → a / c ∈ S F) :
    (∀ c : ℝ, 0 < c → ∀ F, sInf (S (c • F)) = c * sInf (S F)) ∧
    (∀ F G, sInf (S (F + G)) ≤ sInf (S F) + sInf (S G)) := by
  constructor
  · intro c hc F
    have : S (c • F) = c • S F := by
      ext a
      rw [Set.mem_smul_set]
      constructor
      · intro ha
        exact ⟨a / c, hsmul' c hc F a ha, by simp [smul_eq_mul]; field_simp⟩
      · rintro ⟨b, hb, rfl⟩
        exact hsmul c hc F b hb
    rw [this, Real.sInf_smul_of_nonneg hc.le, smul_eq_mul]
  · intro F G
    have h1 : ∀ b ∈ S G, sInf (S (F + G)) - b ≤ sInf (S F) := by
      intro b hb
      refine le_csInf (hne F) fun a ha => ?_
      have := csInf_le (hbdd (F + G)) (hadd F G a b ha hb)
      linarith
    have h2 : sInf (S (F + G)) - sInf (S F) ≤ sInf (S G) := by
      refine le_csInf (hne G) fun b hb => ?_
      have := h1 b hb
      linarith
    linarith

/-- Generic: the functional `c • D ↦ c * N D` on the span of `D` is dominated by a sublinear `N`
with `N 0 ≥ 0`. -/
lemma mkSpan_le {E : Type*} [AddCommGroup E] [Module ℝ E] (N : E → ℝ)
    (N_hom : ∀ c : ℝ, 0 < c → ∀ F, N (c • F) = c * N F)
    (N_add : ∀ F G, N (F + G) ≤ N F + N G) (N_zero : 0 ≤ N 0) (D : E) (c : ℝ) :
    c * N D ≤ N (c • D) := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · have h1 : N 0 ≤ N D + N (-D) := by simpa using N_add D (-D)
    have h2 : c • D = (-c) • (-D) := by simp
    rw [h2, N_hom (-c) (by linarith)]
    nlinarith
  · simpa using N_zero
  · rw [N_hom c hc]

end StochOptCoupling


open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace

set_option linter.unusedSectionVars false

namespace StochOptCoupling

section Mix
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

lemma integral_isMix {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {μ μ' ρ : ProbabilityMeasure X}
    (h : IsMix t μ μ' ρ) {g : X → ℝ} (hg : Integrable g (μ : Measure X))
    (hg' : Integrable g (μ' : Measure X)) :
    ∫ x, g x ∂(ρ : Measure X) =
      t * ∫ x, g x ∂(μ : Measure X) + (1 - t) * ∫ x, g x ∂(μ' : Measure X) := by
  rw [h, integral_add_measure (hg.smul_measure ENNReal.ofReal_ne_top)
    (hg'.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal ht.1, ENNReal.toReal_ofReal (by linarith [ht.2])]
  simp [smul_eq_mul]

lemma exists_isMix {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (μ μ' : ProbabilityMeasure X) :
    ∃ ρ, IsMix t μ μ' ρ := by
  refine ⟨⟨ENNReal.ofReal t • (μ : Measure X) + ENNReal.ofReal (1 - t) • (μ' : Measure X),
    ⟨?_⟩⟩, rfl⟩
  simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add ht.1 (by linarith [ht.2])]
  simp

lemma isMix_self (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (μ : ProbabilityMeasure X) :
    IsMix t μ μ μ := by
  unfold IsMix
  rw [← add_smul, ← ENNReal.ofReal_add ht.1 (by linarith [ht.2])]
  simp

lemma isMix_comp {t : ℝ} {μ μ' ρ : ProbabilityMeasure X} (h : IsMix t μ μ' ρ)
    (P : Kernel X X) :
    P ∘ₘ (ρ : Measure X) = ENNReal.ofReal t • (P ∘ₘ (μ : Measure X)) +
      ENNReal.ofReal (1 - t) • (P ∘ₘ (μ' : Measure X)) := by
  rw [h, Measure.comp_add, Measure.comp_smul, Measure.comp_smul]

/-- The composition of a probability measure with a Markov kernel, as a probability measure. -/
noncomputable def compPM (P : Kernel X X) [IsMarkovKernel P] (μ : ProbabilityMeasure X) :
    ProbabilityMeasure X :=
  ⟨P ∘ₘ (μ : Measure X), inferInstance⟩

@[simp] lemma compPM_coe (P : Kernel X X) [IsMarkovKernel P] (μ : ProbabilityMeasure X) :
    (compPM P μ : Measure X) = P ∘ₘ (μ : Measure X) := rfl

lemma isMix_compPM {t : ℝ} {μ μ' ρ : ProbabilityMeasure X} (h : IsMix t μ μ' ρ)
    (P : Kernel X X) [IsMarkovKernel P] : IsMix t (compPM P μ) (compPM P μ') (compPM P ρ) :=
  isMix_comp h P

end Mix

section Kernel
variable {X : Type*} [MeasurableSpace X]

lemma integral_comp_kernel (μ : Measure X) [IsFiniteMeasure μ] (P : Kernel X X)
    [IsMarkovKernel P] {g : X → ℝ} (hg : Measurable g) (hb : ∃ B, ∀ x, |g x| ≤ B) :
    ∫ y, g y ∂(P ∘ₘ μ) = ∫ x, ∫ y, g y ∂(P x) ∂μ := by
  obtain ⟨B, hB⟩ := hb
  rw [← Measure.snd_compProd, Measure.snd, integral_map measurable_snd.aemeasurable
    hg.aestronglyMeasurable]
  refine Measure.integral_compProd (f := fun p : X × X => g p.2) ?_
  exact Integrable.of_bound (hg.comp measurable_snd).aestronglyMeasurable B
    (Eventually.of_forall fun p => by simpa [Real.norm_eq_abs] using hB p.2)

lemma measurable_integral_kernel (P : Kernel X X) {g : X → ℝ} (hg : Measurable g) :
    Measurable fun x => ∫ y, g y ∂(P x) :=
  (hg.stronglyMeasurable.integral_kernel (κ := P)).measurable

lemma abs_integral_kernel_le (P : Kernel X X) [IsMarkovKernel P] {g : X → ℝ} {B : ℝ}
    (hB : ∀ x, |g x| ≤ B) (x : X) : |∫ y, g y ∂(P x)| ≤ B := by
  rw [← Real.norm_eq_abs]
  have := norm_integral_le_of_norm_le_const (μ := P x) (f := g) (C := B)
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hB y)
  simpa using this

end Kernel

end StochOptCoupling


open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace

set_option linter.unusedSectionVars false

namespace StochOptCoupling

section Sec4
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- The negated cone `[-C] = {h : -h ∈ C}`. -/
def negCone (C : Set (X → ℝ)) : Set (X → ℝ) := {h | -h ∈ C}

lemma neg_mem_negCone {C : Set (X → ℝ)} {g : X → ℝ} (hg : g ∈ C) : -g ∈ negCone C := by
  simpa [negCone] using hg

lemma IsRegularCone.isTestCone_negCone {C : Set (X → ℝ)} (hC : IsRegularCone C) :
    IsTestCone (negCone C) where
  bddUSC h hh := by
    obtain ⟨hl, B, hB⟩ := hC.bddLSC _ hh
    refine ⟨?_, B, fun x => by simpa using hB x⟩
    have := hl.neg
    simpa using this
  add_mem g hg h hh := by
    show -(g + h) ∈ C
    rw [neg_add]; exact hC.add_mem _ hg _ hh
  smul_mem g hg c hc := by
    show -(c • g) ∈ C
    rw [← smul_neg]; exact hC.smul_mem _ hg c hc
  closed_cont u g hu hlim := by
    show -g ∈ C
    refine hC.closed_cont (fun n => -u n) (-g) (fun n => ⟨(hu n).1, (hu n).2.neg⟩) ?_
    rw [Metric.tendstoUniformly_iff] at hlim ⊢
    intro ε hε
    filter_upwards [hlim ε hε] with n hn x
    simpa [Real.dist_eq, abs_sub_comm, neg_sub_neg] using hn x
  const_mem c := by
    show -(fun _ => c) ∈ C
    have e : -(fun _ : X => c) = fun _ => -c := by ext; simp
    rw [e]; exact hC.const_mem (-c)
  approx_above g hg := by
    obtain ⟨u, hu, hmono, hlim⟩ := hC.approx_below (-g) hg
    refine ⟨fun n => -u n, fun n => ⟨by simpa [negCone] using (hu n).1, (hu n).2.neg⟩,
      fun a b hab x => by simpa using hmono hab x, fun x => ?_⟩
    simpa using (hlim x).neg
  closed_dec u g hu hanti hB hlim := by
    show -g ∈ C
    obtain ⟨B, hB⟩ := hB
    refine hC.closed_inc (fun n => -u n) (-g) hu (fun a b hab x => by simpa using hanti hab x)
      ⟨B, fun x => by simpa using hB x⟩ fun x => by simpa using (hlim x).neg

lemma maxClosed_iff_minClosed_negCone (C : Set (X → ℝ)) :
    MaxClosed C ↔ MinClosed (negCone C) := by
  constructor
  · intro h g₁ hg₁ g₂ hg₂
    have := h _ hg₁ _ hg₂
    show -(fun x => min (g₁ x) (g₂ x)) ∈ C
    convert this using 1
    ext x; simp [max_neg_neg]
  · intro h g₁ hg₁ g₂ hg₂
    have := h (-g₁) (neg_mem_negCone hg₁) (-g₂) (neg_mem_negCone hg₂)
    simp only [negCone, Set.mem_ofPred_eq] at this
    convert this using 1
    ext x; simp [min_neg_neg]

lemma valueLE_iff_stochLE {C : Set (X → ℝ)} (μ ν : ProbabilityMeasure X) :
    ValueLE C μ ν ↔ StochLE (negCone C) (ν : Measure X) (μ : Measure X) := by
  constructor
  · intro h g hg
    have := h _ hg
    simp only [Pi.neg_apply, integral_neg] at this
    linarith
  · intro h g hg
    have := h (-g) (by simpa [negCone] using hg)
    simp only [Pi.neg_apply, integral_neg] at this
    linarith

lemma IsRegularCone.measurable_of_mem [OpensMeasurableSpace X] {C : Set (X → ℝ)}
    (hC : IsRegularCone C) {g : X → ℝ} (hg : g ∈ C) : Measurable g :=
  (hC.bddLSC g hg).1.measurable

lemma IsRegularCone.integrable_of_mem [OpensMeasurableSpace X] {C : Set (X → ℝ)}
    (hC : IsRegularCone C) {g : X → ℝ} (hg : g ∈ C) (μ : Measure X) [IsFiniteMeasure μ] :
    Integrable g μ := by
  obtain ⟨-, B, hB⟩ := hC.bddLSC g hg
  exact Integrable.of_bound (hC.measurable_of_mem hg).aestronglyMeasurable B
    (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hB x)

/-- `δ_x ⪯_C η` in integral form. -/
lemma stochLE_negCone_dirac_iff [OpensMeasurableSpace X] {C : Set (X → ℝ)}
    (hC : IsRegularCone C) (η : Measure X) (x : X) :
    StochLE (negCone C) η (Measure.dirac x) ↔ ∀ g ∈ C, g x ≤ ∫ y, g y ∂η := by
  constructor
  · intro h g hg
    have := h (-g) (neg_mem_negCone hg)
    simp only [Pi.neg_apply, integral_neg] at this
    rw [integral_dirac' _ _ (hC.measurable_of_mem hg).stronglyMeasurable] at this
    linarith
  · intro h g hg
    have hm : Measurable g := by simpa using (hC.measurable_of_mem hg).neg
    have := h _ hg
    simp only [Pi.neg_apply, integral_neg] at this
    rw [integral_dirac' _ _ hm.stronglyMeasurable]
    linarith

lemma dirac_comp (P : Kernel X X) (x : X) : P ∘ₘ Measure.dirac x = P x :=
  Measure.dirac_bind P.measurable x

/-- The kernel equal to `η` at `x` and to the identity elsewhere. -/
noncomputable def kernelAt [MeasurableSingletonClass X] (x : X) (η : ProbabilityMeasure X) :
    Kernel X X := by
  classical
  exact Kernel.piecewise (measurableSet_singleton x) (Kernel.const X (η : Measure X))
    (Kernel.deterministic id measurable_id)

instance [MeasurableSingletonClass X] (x : X) (η : ProbabilityMeasure X) :
    IsMarkovKernel (kernelAt x η) := by
  unfold kernelAt; infer_instance

lemma kernelAt_apply_self [MeasurableSingletonClass X] (x : X) (η : ProbabilityMeasure X) :
    kernelAt x η x = (η : Measure X) := by
  classical
  unfold kernelAt
  rw [Kernel.piecewise_apply]
  simp

lemma kernelAt_apply_ne [MeasurableSingletonClass X] (x : X) (η : ProbabilityMeasure X) {y : X}
    (hy : y ≠ x) : kernelAt x η y = Measure.dirac y := by
  classical
  unfold kernelAt
  rw [Kernel.piecewise_apply]
  simp [hy, Kernel.deterministic_apply]

end Sec4

end StochOptCoupling


open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace

set_option linter.unusedSectionVars false

namespace StochOptCoupling

section M6
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

lemma IsBddLSC.measurable' {g : X → ℝ} (hg : IsBddLSC g) : Measurable g := hg.1.measurable

lemma IsBddLSC.integrable' {g : X → ℝ} (hg : IsBddLSC g) (μ : Measure X) [IsFiniteMeasure μ] :
    Integrable g μ := by
  obtain ⟨B, hB⟩ := hg.2
  exact Integrable.of_bound hg.measurable'.aestronglyMeasurable B
    (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hB x)

lemma Psi_anti {C C' : Set (X → ℝ)} (h : C ⊆ C') : Psi C' ⊆ Psi C :=
  fun _ hP => ⟨hP.1, fun g hg x => hP.2 g (h hg) x⟩

lemma Phi_anti {Ps Ps' : Set (Kernel X X)} (h : Ps ⊆ Ps') : Phi Ps' ⊆ Phi Ps :=
  fun _ hg => ⟨hg.1, fun P hP x => hg.2 P (h hP) x⟩

lemma kernelSetConvex_Psi' {C : Set (X → ℝ)} (hC : ∀ g ∈ C, IsBddLSC g) :
    KernelSetConvex (Psi C) := by
  intro P hP Q hQ t ht R hR
  have hPm := hP.1
  have hQm := hQ.1
  have hRm : IsMarkovKernel R := ⟨fun x => ⟨by
    rw [hR x]
    simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add ht.1 (by linarith [ht.2])]
    simp⟩⟩
  refine ⟨hRm, fun g hg x => ?_⟩
  have hi : ∀ (m : Measure X) [IsFiniteMeasure m], Integrable g m :=
    fun m _ => (hC g hg).integrable' m
  rw [hR x, integral_add_measure ((hi _).smul_measure ENNReal.ofReal_ne_top)
    ((hi _).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal ht.1, ENNReal.toReal_ofReal (by linarith [ht.2])]
  have h1 := hP.2 g hg x
  have h2 := hQ.2 g hg x
  simp only [smul_eq_mul]
  have h3 : 0 ≤ 1 - t := by linarith [ht.2]
  nlinarith [ht.1]

lemma isRectangular_Psi (C : Set (X → ℝ)) : IsRectangular (Psi C) := by
  intro P hP hsec
  refine ⟨hP, fun g hg x => ?_⟩
  obtain ⟨Q, hQ, hQx⟩ := hsec x
  rw [← hQx]
  exact hQ.2 g hg x

lemma compositionClosed_Psi' {C : Set (X → ℝ)} (hC : ∀ g ∈ C, IsBddLSC g) :
    CompositionClosed (Psi C) := by
  intro P₁ hP₁ P₂ hP₂
  haveI := hP₁.1
  haveI := hP₂.1
  refine ⟨inferInstance, fun g hg x => ?_⟩
  have hgm := (hC g hg).measurable'
  obtain ⟨B, hB⟩ := (hC g hg).2
  rw [Kernel.comp_apply]
  change g x ≤ ∫ y, g y ∂(P₁ ∘ₘ P₂ x)
  rw [integral_comp_kernel (P₂ x) P₁ hgm ⟨B, hB⟩]
  refine (hP₂.2 g hg x).trans (integral_mono ((hC g hg).integrable' _) ?_ fun y =>
    hP₁.2 g hg y)
  exact Integrable.of_bound (measurable_integral_kernel P₁ hgm).aestronglyMeasurable B
    (Eventually.of_forall fun y => by
      simpa [Real.norm_eq_abs] using abs_integral_kernel_le P₁ hB y)

variable [CompactSpace X] [BorelSpace X] [MeasurableSingletonClass X]

lemma hasClosedGraph_Psi' {C : Set (X → ℝ)} (hC : ∀ g ∈ C, IsBddLSC g)
    (happ : AdmitsContApproxBelow C) : HasClosedGraph (Psi C) := by
  unfold HasClosedGraph
  have key : ∀ (x : X) (η : ProbabilityMeasure X),
      (∀ g ∈ C, Continuous g → g x ≤ ∫ y, g y ∂(η : Measure X)) →
      ∀ g ∈ C, g x ≤ ∫ y, g y ∂(η : Measure X) := by
    intro x η h g hg
    obtain ⟨u, hu, hmono, hlim⟩ := happ g hg
    have hug : ∀ n y, u n y ≤ g y := fun n y =>
      (show Monotone fun n => u n y from fun a b hab => hmono hab y).ge_of_tendsto (hlim y) n
    refine le_of_tendsto (hlim x) (Eventually.of_forall fun n => ?_)
    exact (h _ (hu n).1 (hu n).2).trans
      (integral_mono ((hC _ (hu n).1).integrable' _) ((hC g hg).integrable' _) (hug n))
  have : {q : X × ProbabilityMeasure X | (q.2 : Measure X) ∈ kernelSection (Psi C) q.1} =
      ⋂ g ∈ {g : C(X, ℝ) | (g : X → ℝ) ∈ C},
        {q : X × ProbabilityMeasure X | g q.1 ≤ ∫ y, g y ∂(q.2 : Measure X)} := by
    ext ⟨x, η⟩
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · rintro ⟨P, hP, hPx⟩ g hg
      rw [← hPx]
      exact hP.2 g hg x
    · intro h
      have h' := key x η fun g hg hgc => h ⟨g, hgc⟩ hg
      refine ⟨kernelAt x η, ⟨inferInstance, fun g hg y => ?_⟩, kernelAt_apply_self x η⟩
      by_cases hy : y = x
      · subst hy; rw [kernelAt_apply_self]; exact h' g hg
      · rw [kernelAt_apply_ne x η hy, integral_dirac]
  rw [this]
  exact isClosed_biInter fun g _ => isClosed_le (g.continuous.comp continuous_fst)
    ((ProbabilityMeasure.continuous_integral_continuousMap g).comp continuous_snd)

end M6

section M6c
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [CompactSpace X]

lemma Phi_add {Ps : Set (Kernel X X)} (hm : ∀ P ∈ Ps, IsMarkovKernel P) :
    ∀ g ∈ Phi Ps, ∀ h ∈ Phi Ps, g + h ∈ Phi Ps := by
  rintro g ⟨hg, hgP⟩ h ⟨hh, hhP⟩
  obtain ⟨B₁, hB₁⟩ := hg.2
  obtain ⟨B₂, hB₂⟩ := hh.2
  refine ⟨⟨hg.1.add hh.1, B₁ + B₂, fun x => (abs_add_le _ _).trans (add_le_add (hB₁ x) (hB₂ x))⟩,
    fun P hP x => ?_⟩
  haveI := hm P hP
  simp only [Pi.add_apply]
  rw [integral_add (hg.integrable' _) (hh.integrable' _)]
  exact add_le_add (hgP P hP x) (hhP P hP x)

lemma Phi_smul {Ps : Set (Kernel X X)} (hm : ∀ P ∈ Ps, IsMarkovKernel P) :
    ∀ g ∈ Phi Ps, ∀ c : ℝ, 0 ≤ c → c • g ∈ Phi Ps := by
  rintro g ⟨hg, hgP⟩ c hc
  obtain ⟨B, hB⟩ := hg.2
  refine ⟨⟨?_, c * B, fun x => ?_⟩, fun P hP x => ?_⟩
  · exact (continuous_const_mul c).comp_lowerSemicontinuous hg.1
      (fun a b hab => mul_le_mul_of_nonneg_left hab hc)
  · simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (hB x) hc
  · simp only [Pi.smul_apply, smul_eq_mul]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hgP P hP x) hc

lemma const_mem_Phi {Ps : Set (Kernel X X)} (hm : ∀ P ∈ Ps, IsMarkovKernel P) (c : ℝ) :
    (fun _ => c) ∈ Phi Ps := by
  refine ⟨⟨lowerSemicontinuous_const, |c|, fun _ => le_rfl⟩, fun P hP x => ?_⟩
  haveI := hm P hP
  simp

lemma Phi_closed_inc {Ps : Set (Kernel X X)} (hm : ∀ P ∈ Ps, IsMarkovKernel P) :
    ∀ (u : ℕ → X → ℝ) (g : X → ℝ), (∀ n, u n ∈ Phi Ps) → Monotone u →
      (∃ B : ℝ, ∀ x, |g x| ≤ B) → (∀ x, Tendsto (fun n => u n x) atTop (𝓝 (g x))) →
        g ∈ Phi Ps := by
  intro u g hu hmono hB hlim
  have hug : ∀ n y, u n y ≤ g y := fun n y =>
    (show Monotone fun n => u n y from fun a b hab => hmono hab y).ge_of_tendsto (hlim y) n
  have hlsc : LowerSemicontinuous g := by
    intro x y hy
    obtain ⟨n, hn⟩ := ((hlim x).eventually (lt_mem_nhds hy)).exists
    exact ((hu n).1.1 x y hn).mono fun x' hx' => hx'.trans_le (hug n x')
  have hgm : Measurable g :=
    measurable_of_tendsto_metrizable' atTop (fun n => (hu n).1.measurable')
      (tendsto_pi_nhds.2 hlim)
  refine ⟨⟨hlsc, hB⟩, fun P hP x => ?_⟩
  haveI := hm P hP
  obtain ⟨B, hB⟩ := hB
  have hgi : Integrable g (P x) := Integrable.of_bound hgm.aestronglyMeasurable B
    (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hB x)
  refine le_of_tendsto (hlim x) (Eventually.of_forall fun n => ?_)
  exact ((hu n).2 P hP x).trans (integral_mono ((hu n).1.integrable' _) hgi (hug n))

lemma Phi_closed_cont {Ps : Set (Kernel X X)} (hm : ∀ P ∈ Ps, IsMarkovKernel P) :
    ∀ (u : ℕ → X → ℝ) (g : X → ℝ), (∀ n, u n ∈ Phi Ps ∧ Continuous (u n)) →
      TendstoUniformly u g atTop → g ∈ Phi Ps := by
  intro u g hu hunif
  have hgc : Continuous g := hunif.continuous (Eventually.of_forall fun n => (hu n).2).frequently
  obtain ⟨B, hB⟩ := (isCompact_univ.image (hgc.abs)).isBounded.bddAbove
  have hB' : ∀ x, |g x| ≤ B := fun x => hB ⟨x, Set.mem_univ _, rfl⟩
  refine ⟨⟨hgc.lowerSemicontinuous, B, hB'⟩, fun P hP x => ?_⟩
  haveI := hm P hP
  have hlimx : ∀ y, Tendsto (fun n => u n y) atTop (𝓝 (g y)) := fun y => hunif.tendsto_at y
  have hint : Tendsto (fun n => ∫ y, u n y ∂(P x)) atTop (𝓝 (∫ y, g y ∂(P x))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => B + 1)
      (Eventually.of_forall fun n => (hu n).2.aestronglyMeasurable) ?_ (integrable_const _)
      (Eventually.of_forall hlimx)
    have := Metric.tendstoUniformly_iff.1 hunif 1 one_pos
    filter_upwards [this] with n hn
    refine Eventually.of_forall fun y => ?_
    have h1 := hn y
    rw [Real.dist_eq] at h1
    rw [Real.norm_eq_abs]
    have h2 := hB' y
    rw [abs_lt] at h1
    rw [abs_le] at h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  exact le_of_tendsto_of_tendsto (hlimx x) hint
    (Eventually.of_forall fun n => (hu n).1.2 P hP x)

end M6c

/-- **Lemma 6.** -/
theorem lemma_6' {X : Type*} [TopologicalSpace X] [CompactSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] :
    ((∀ C C' : Set (X → ℝ), (∀ g ∈ C', IsBddLSC g) → C ⊆ C' → Psi C' ⊆ Psi C) ∧
      (∀ Ps Ps' : Set (Kernel X X), (∀ P ∈ Ps', IsMarkovKernel P) → Ps ⊆ Ps' →
        Phi Ps' ⊆ Phi Ps)) ∧
    (∀ C : Set (X → ℝ), (∀ g ∈ C, IsBddLSC g) → AdmitsContApproxBelow C →
      KernelSetConvex (Psi C) ∧ IsRectangular (Psi C) ∧ CompositionClosed (Psi C) ∧
        HasClosedGraph (Psi C)) ∧
    (∀ Ps : Set (Kernel X X), (∀ P ∈ Ps, IsMarkovKernel P) →
      MaxClosed (Phi Ps) ∧
      (∀ g ∈ Phi Ps, ∀ h ∈ Phi Ps, g + h ∈ Phi Ps) ∧
      (∀ g ∈ Phi Ps, ∀ c : ℝ, 0 ≤ c → c • g ∈ Phi Ps) ∧
      (fun _ => (1 : ℝ)) ∈ Phi Ps ∧ (fun _ => (-1 : ℝ)) ∈ Phi Ps ∧
      (∀ (u : ℕ → X → ℝ) (g : X → ℝ), (∀ n, u n ∈ Phi Ps) → Monotone u →
        (∃ B : ℝ, ∀ x, |g x| ≤ B) → (∀ x, Tendsto (fun n => u n x) atTop (𝓝 (g x))) →
          g ∈ Phi Ps) ∧
      (∀ (u : ℕ → X → ℝ) (g : X → ℝ), (∀ n, u n ∈ Phi Ps ∧ Continuous (u n)) →
        TendstoUniformly u g atTop → g ∈ Phi Ps)) ∧
    (∀ C : Set (X → ℝ), (∀ g ∈ C, IsBddLSC g) → C ⊆ Phi (Psi C)) ∧
    (∀ Ps : Set (Kernel X X), (∀ P ∈ Ps, IsMarkovKernel P) → Ps ⊆ Psi (Phi Ps)) := by
  refine ⟨⟨fun C C' _ h => Psi_anti h, fun Ps Ps' _ h => Phi_anti h⟩,
    fun C hC happ => ⟨kernelSetConvex_Psi' hC, isRectangular_Psi C, compositionClosed_Psi' hC,
      hasClosedGraph_Psi' hC happ⟩,
    fun Ps hm => ⟨?_, Phi_add hm, Phi_smul hm, const_mem_Phi hm 1, const_mem_Phi hm (-1),
      Phi_closed_inc hm, Phi_closed_cont hm⟩,
    fun C hC g hg => ⟨hC g hg, fun P hP x => hP.2 g hg x⟩,
    fun Ps hm P hP => ⟨hm P hP, fun g hg x => hg.2 P hP x⟩⟩
  -- max-closure
  rintro g₁ ⟨hg₁, hP₁⟩ g₂ ⟨hg₂, hP₂⟩
  obtain ⟨B₁, hB₁⟩ := hg₁.2
  obtain ⟨B₂, hB₂⟩ := hg₂.2
  have hl : IsBddLSC (fun x => max (g₁ x) (g₂ x)) := by
    refine ⟨hg₁.1.sup hg₂.1, max B₁ B₂, fun x => ?_⟩
    have h1 := hB₁ x
    have h2 := hB₂ x
    rw [abs_le] at h1 h2 ⊢
    constructor
    · exact le_max_of_le_left (by linarith [le_max_left B₁ B₂])
    · exact max_le (h1.2.trans (le_max_left _ _)) (h2.2.trans (le_max_right _ _))
  refine ⟨hl, fun P hP x => ?_⟩
  haveI := hm P hP
  exact max_le ((hP₁ P hP x).trans (integral_mono (hg₁.integrable' _) (hl.integrable' _)
      fun y => le_max_left _ _))
    ((hP₂ P hP x).trans (integral_mono (hg₂.integrable' _) (hl.integrable' _)
      fun y => le_max_right _ _))

end StochOptCoupling


open MeasureTheory ProbabilityTheory Filter Topology StochOptCoupling

theorem solution {X : Type*} [TopologicalSpace X] [CompactSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] :
    -- (a)
    ((∀ C C' : Set (X → ℝ), (∀ g ∈ C', IsBddLSC g) → C ⊆ C' → Psi C' ⊆ Psi C) ∧
      (∀ Ps Ps' : Set (Kernel X X), (∀ P ∈ Ps', IsMarkovKernel P) → Ps ⊆ Ps' →
        Phi Ps' ⊆ Phi Ps)) ∧
    -- (b)
    (∀ C : Set (X → ℝ), (∀ g ∈ C, IsBddLSC g) → AdmitsContApproxBelow C →
      KernelSetConvex (Psi C) ∧ IsRectangular (Psi C) ∧ CompositionClosed (Psi C) ∧
        HasClosedGraph (Psi C)) ∧
    -- (c)
    (∀ Ps : Set (Kernel X X), (∀ P ∈ Ps, IsMarkovKernel P) →
      MaxClosed (Phi Ps) ∧
      (∀ g ∈ Phi Ps, ∀ h ∈ Phi Ps, g + h ∈ Phi Ps) ∧
      (∀ g ∈ Phi Ps, ∀ c : ℝ, 0 ≤ c → c • g ∈ Phi Ps) ∧
      (fun _ => (1 : ℝ)) ∈ Phi Ps ∧ (fun _ => (-1 : ℝ)) ∈ Phi Ps ∧
      (∀ (u : ℕ → X → ℝ) (g : X → ℝ), (∀ n, u n ∈ Phi Ps) → Monotone u →
        (∃ B : ℝ, ∀ x, |g x| ≤ B) → (∀ x, Tendsto (fun n => u n x) atTop (𝓝 (g x))) →
          g ∈ Phi Ps) ∧
      (∀ (u : ℕ → X → ℝ) (g : X → ℝ), (∀ n, u n ∈ Phi Ps ∧ Continuous (u n)) →
        TendstoUniformly u g atTop → g ∈ Phi Ps)) ∧
    -- (d)
    (∀ C : Set (X → ℝ), (∀ g ∈ C, IsBddLSC g) → C ⊆ Phi (Psi C)) ∧
    -- (e)
    (∀ Ps : Set (Kernel X X), (∀ P ∈ Ps, IsMarkovKernel P) → Ps ⊆ Psi (Phi Ps)) :=
  StochOptCoupling.lemma_6'
