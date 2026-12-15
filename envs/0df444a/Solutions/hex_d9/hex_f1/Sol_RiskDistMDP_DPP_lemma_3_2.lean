-- Prove2me | solution 1 for RiskDistMDP.DPP.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:12:43.113424+00:00
-- url     : https://prove2.me/submissions/e5ab7fa6-d27c-4c07-9d52-742cb42f8e60

import Mathlib
import Definitions.hex_57.hex_6d.Def_RiskDistMDP_DPP_RiskMDP
import Definitions.hex_a4.hex_bd.Def_RiskDistMDP_DPP_Assumption213
import Definitions.hex_5b.hex_56.Def_RiskDistMDP_DPP_H
import Definitions.hex_4a.hex_96.Def_RiskDistMDP_DPP_H0
import Definitions.hex_69.hex_fa.Def_RiskDistMDP_DPP_MarkovPolicies
import Definitions.hex_65.hex_f0.Def_RiskDistMDP_DPP_IsLinf

set_option autoImplicit false

open MeasureTheory Filter Set Topology
open RiskDistMDP.DPP

namespace RDAux

lemma inPb_dirac (c : ℝ) : InPb (Measure.dirac c) := by
  refine ⟨inferInstance, ⌈|c|⌉₊, ?_⟩
  rw [Measure.dirac_apply' _ (measurableSet_Icc.compl)]
  have : c ∈ Icc (-(⌈|c|⌉₊:ℝ)) ⌈|c|⌉₊ := abs_le.mp (Nat.le_ceil |c|)
  simp [this]

lemma dirac_shift (c : ℝ) : (Measure.dirac (0:ℝ)).map (fun r => r + c) = Measure.dirac c := by
  have h := Measure.map_dirac (f := fun r : ℝ => r + c) (0:ℝ)
  simpa using h

lemma sigma_dirac {σ : Measure ℝ → EReal} (hσ : IsDistRiskMeasure σ) (c : ℝ) :
    σ (Measure.dirac c) = σ (Measure.dirac 0) + (c:EReal) := by
  rw [← dirac_shift c]; exact hσ.2.1 _ (inPb_dirac 0) c

lemma sigma_le {σ : Measure ℝ → EReal} (hσ : IsDistRiskMeasure σ) {μ : Measure ℝ} (hμ : InPb μ)
    (M : ℝ) (h : μ (Ioi M) = 0) : σ μ ≤ σ (Measure.dirac 0) + (M:EReal) := by
  rw [← sigma_dirac hσ]
  refine hσ.2.2.1 μ _ hμ (inPb_dirac M) (fun r => ?_)
  rw [Measure.dirac_apply' _ measurableSet_Iic]
  haveI := hμ.1
  by_cases hr : M ≤ r
  · have h1 : μ (Iic r)ᶜ = 0 :=
      measure_mono_null (by intro y hy; simp at hy ⊢; linarith) h
    rw [(prob_compl_eq_zero_iff measurableSet_Iic).mp h1]
    exact Set.indicator_le_self' (by simp) _ |>.trans (by simp)
  · have : M ∉ Iic r := by simpa using hr
    simp [this]

lemma sigma_ge {σ : Measure ℝ → EReal} (hσ : IsDistRiskMeasure σ) {μ : Measure ℝ} (hμ : InPb μ)
    (M : ℝ) (h : μ (Iio M) = 0) : σ (Measure.dirac 0) + (M:EReal) ≤ σ μ := by
  rw [← sigma_dirac hσ]
  refine hσ.2.2.1 _ μ (inPb_dirac M) hμ (fun r => ?_)
  rw [Measure.dirac_apply' _ measurableSet_Iic]
  haveI := hμ.1
  by_cases hr : M ≤ r
  · have : M ∈ Iic r := hr
    simp [this, prob_le_one]
  · have : μ (Iic r) = 0 :=
      measure_mono_null (by intro y hy; simp at hy ⊢; rw [not_le] at hr; linarith) h
    simp [this]

lemma inPb_of_null {μ : Measure ℝ} [IsProbabilityMeasure μ] (M : ℝ)
    (h : μ (Icc (-M) M)ᶜ = 0) : InPb μ := by
  refine ⟨inferInstance, ⌈M⌉₊, measure_mono_null ?_ h⟩
  have := Nat.le_ceil M
  intro y hy; simp only [mem_compl_iff, mem_Icc, not_and_or, not_le] at hy ⊢
  rcases hy with h1 | h1
  · left; linarith
  · right; linarith

section bindlaw
variable {𝔸 𝕏 : Type*} [MeasurableSpace 𝔸] [MeasurableSpace 𝕏]

lemma kmeas (κ : 𝔸 → Measure 𝕏) (hκ : Measurable κ) [∀ a, IsProbabilityMeasure (κ a)]
    (g : 𝔸 → 𝕏 → ℝ) (hg : Measurable (Function.uncurry g)) :
    Measurable (fun a => (κ a).map (g a)) := by
  refine Measure.measurable_of_measurable_coe _ (fun S hS => ?_)
  have hga : ∀ a, Measurable (g a) := fun a => hg.comp measurable_prodMk_left
  simp_rw [fun a => Measure.map_apply (hga a) hS]
  let K : ProbabilityTheory.Kernel 𝔸 𝕏 := ⟨κ, hκ⟩
  haveI : ProbabilityTheory.IsMarkovKernel K :=
    ⟨fun a => by show IsProbabilityMeasure (κ a); infer_instance⟩
  exact ProbabilityTheory.Kernel.measurable_kernel_prodMk_left (κ := K) (hg hS)

/-- the bind law -/
noncomputable def Lg (l : Measure 𝔸) (κ : 𝔸 → Measure 𝕏) (g : 𝔸 → 𝕏 → ℝ) : Measure ℝ :=
  l.bind fun a => (κ a).map (g a)

lemma Lg_apply (l : Measure 𝔸) (κ : 𝔸 → Measure 𝕏) (hκ : Measurable κ)
    [∀ a, IsProbabilityMeasure (κ a)]
    (g : 𝔸 → 𝕏 → ℝ) (hg : Measurable (Function.uncurry g)) {S : Set ℝ} (hS : MeasurableSet S) :
    Lg l κ g S = ∫⁻ a, κ a (g a ⁻¹' S) ∂l := by
  have hga : ∀ a, Measurable (g a) := fun a => hg.comp measurable_prodMk_left
  unfold Lg
  rw [Measure.bind_apply hS (kmeas κ hκ g hg).aemeasurable]
  simp_rw [fun a => Measure.map_apply (hga a) hS]

lemma Lg_prob (l : Measure 𝔸) [IsProbabilityMeasure l] (κ : 𝔸 → Measure 𝕏) (hκ : Measurable κ)
    [∀ a, IsProbabilityMeasure (κ a)]
    (g : 𝔸 → 𝕏 → ℝ) (hg : Measurable (Function.uncurry g)) : IsProbabilityMeasure (Lg l κ g) := by
  refine ⟨?_⟩
  rw [Lg_apply l κ hκ g hg MeasurableSet.univ]
  simp

lemma Lg_null (l : Measure 𝔸) (κ : 𝔸 → Measure 𝕏) (hκ : Measurable κ)
    [∀ a, IsProbabilityMeasure (κ a)]
    (g : 𝔸 → 𝕏 → ℝ) (hg : Measurable (Function.uncurry g)) {S : Set ℝ} (hS : MeasurableSet S)
    (h : ∀ a y, g a y ∉ S) : Lg l κ g S = 0 := by
  rw [Lg_apply l κ hκ g hg hS]
  have : ∀ a, g a ⁻¹' S = ∅ := fun a => by ext y; simpa using h a y
  simp [this]

lemma Lg_mono (l : Measure 𝔸) (κ : 𝔸 → Measure 𝕏) (hκ : Measurable κ)
    [∀ a, IsProbabilityMeasure (κ a)]
    (g g' : 𝔸 → 𝕏 → ℝ) (hg : Measurable (Function.uncurry g))
    (hg' : Measurable (Function.uncurry g')) (h : ∀ a y, g a y ≤ g' a y) (r : ℝ) :
    Lg l κ g' (Iic r) ≤ Lg l κ g (Iic r) := by
  rw [Lg_apply l κ hκ g hg measurableSet_Iic, Lg_apply l κ hκ g' hg' measurableSet_Iic]
  refine lintegral_mono (fun a => measure_mono ?_)
  intro y hy; simp only [mem_preimage, mem_Iic] at hy ⊢; exact (h a y).trans hy

lemma Lg_shift (l : Measure 𝔸) (κ : 𝔸 → Measure 𝕏) (hκ : Measurable κ)
    [∀ a, IsProbabilityMeasure (κ a)]
    (g : 𝔸 → 𝕏 → ℝ) (hg : Measurable (Function.uncurry g)) (d : ℝ) :
    Lg l κ (fun a y => g a y + d) = (Lg l κ g).map (fun r => r + d) := by
  have hg' : Measurable (Function.uncurry (fun a y => g a y + d)) := hg.add_const d
  ext S hS
  have hm : Measurable (fun r : ℝ => r + d) := by fun_prop
  rw [Measure.map_apply hm hS, Lg_apply l κ hκ _ hg' hS, Lg_apply l κ hκ g hg (hm hS)]
  rfl

end bindlaw

section mdp
variable {𝕏 𝔸 : Type*} [TopologicalSpace 𝕏] [MeasurableSpace 𝕏]
    [TopologicalSpace 𝔸] [MeasurableSpace 𝔸]

/-- the integrand of `lawG`. -/
def gfun (R : RiskMDP 𝕏 𝔸) (t : ℕ) (x : 𝕏) (v : 𝕏 → ℝ) : 𝔸 → 𝕏 → ℝ :=
  fun a y => R.C t x a y + R.γ * v y

lemma lawG_eq (R : RiskMDP 𝕏 𝔸) (t : ℕ) (x : 𝕏) (l : ProbabilityMeasure 𝔸) (v : 𝕏 → ℝ) :
    lawG R t x l v = Lg (l : Measure 𝔸) (fun a => (R.P t x a : Measure 𝕏)) (gfun R t x v) := rfl

lemma kappa_meas (R : RiskMDP 𝕏 𝔸) (hR : R.Standing) (t : ℕ) (ht : 1 ≤ t) (x : 𝕏) :
    Measurable (fun a => (R.P t x a : Measure 𝕏)) :=
  measurable_subtype_coe.comp ((hR.model.P_meas t ht).comp measurable_prodMk_left)

lemma gfun_meas (R : RiskMDP 𝕏 𝔸) (hR : R.Standing) (t : ℕ) (ht : 1 ≤ t) (x : 𝕏)
    (v : 𝕏 → ℝ) (hv : Measurable v) : Measurable (Function.uncurry (gfun R t x v)) := by
  have h1 : Measurable (fun q : 𝔸 × 𝕏 => R.C t x q.1 q.2) :=
    (hR.model.C_meas t ht).comp (measurable_prodMk_left (x := x))
  exact h1.add ((hv.comp measurable_snd).const_mul _)

lemma gfun_bound (R : RiskMDP 𝕏 𝔸) (hR : R.Standing) (b : ℕ → ℝ) (hiv : A213iv R.toBorelMDP b)
    (t : ℕ) (ht : 1 ≤ t) (x : 𝕏) (v : 𝕏 → ℝ) (c : ℝ) (hc : ∀ y, |v y| ≤ c) (a : 𝔸) (y : 𝕏) :
    |gfun R t x v a y| ≤ b t + R.γ * c := by
  unfold gfun
  refine (abs_add_le _ _).trans (add_le_add ((hiv t ht).2.2 x a y) ?_)
  rw [abs_mul, abs_of_nonneg hR.γ_nonneg]
  exact mul_le_mul_of_nonneg_left (hc y) hR.γ_nonneg

lemma lawG_prob (R : RiskMDP 𝕏 𝔸) (hR : R.Standing) (t : ℕ) (ht : 1 ≤ t) (x : 𝕏)
    (l : ProbabilityMeasure 𝔸) (v : 𝕏 → ℝ) (hv : Measurable v) :
    IsProbabilityMeasure (lawG R t x l v) :=
  Lg_prob _ _ (kappa_meas R hR t ht x) _ (gfun_meas R hR t ht x v hv)

lemma lawG_null (R : RiskMDP 𝕏 𝔸) (hR : R.Standing) (t : ℕ) (ht : 1 ≤ t) (x : 𝕏)
    (l : ProbabilityMeasure 𝔸) (v : 𝕏 → ℝ) (hv : Measurable v) {S : Set ℝ} (hS : MeasurableSet S)
    (h : ∀ a y, gfun R t x v a y ∉ S) : lawG R t x l v S = 0 :=
  Lg_null _ _ (kappa_meas R hR t ht x) _ (gfun_meas R hR t ht x v hv) hS h

lemma lawG_inPb (R : RiskMDP 𝕏 𝔸) (hR : R.Standing) (b : ℕ → ℝ) (hiv : A213iv R.toBorelMDP b)
    (t : ℕ) (ht : 1 ≤ t) (x : 𝕏) (l : ProbabilityMeasure 𝔸) (v : 𝕏 → ℝ) (hv : IsLinf v) :
    InPb (lawG R t x l v) := by
  obtain ⟨c, hc⟩ := hv.2
  haveI := lawG_prob R hR t ht x l v hv.1
  refine inPb_of_null (b t + R.γ * c) (lawG_null R hR t ht x l v hv.1 measurableSet_Icc.compl ?_)
  intro a y hy
  exact hy (abs_le.mp (gfun_bound R hR b hiv t ht x v c hc a y))

lemma G_upper (R : RiskMDP 𝕏 𝔸) (hR : R.Standing) (b : ℕ → ℝ) (hiv : A213iv R.toBorelMDP b)
    (t : ℕ) (ht : 1 ≤ t) (x : 𝕏) (l : ProbabilityMeasure 𝔸) (v : 𝕏 → ℝ) (hv : IsLinf v)
    (c : ℝ) (hc : ∀ y, |v y| ≤ c) :
    G R t l v x ≤ R.σ t x (Measure.dirac 0) + ((b t + R.γ * c : ℝ) : EReal) := by
  refine sigma_le (hR.risk.2 t ht x) (lawG_inPb R hR b hiv t ht x l v hv) _
    (lawG_null R hR t ht x l v hv.1 measurableSet_Ioi ?_)
  intro a y hy
  exact absurd (abs_le.mp (gfun_bound R hR b hiv t ht x v c hc a y)).2 (not_le.mpr hy)

lemma G_lower (R : RiskMDP 𝕏 𝔸) (hR : R.Standing) (b : ℕ → ℝ) (hiv : A213iv R.toBorelMDP b)
    (t : ℕ) (ht : 1 ≤ t) (x : 𝕏) (l : ProbabilityMeasure 𝔸) (v : 𝕏 → ℝ) (hv : IsLinf v)
    (c : ℝ) (hc : ∀ y, |v y| ≤ c) :
    R.σ t x (Measure.dirac 0) + ((-(b t + R.γ * c) : ℝ) : EReal) ≤ G R t l v x := by
  refine sigma_ge (hR.risk.2 t ht x) (lawG_inPb R hR b hiv t ht x l v hv) _
    (lawG_null R hR t ht x l v hv.1 measurableSet_Iio ?_)
  intro a y hy
  exact absurd (abs_le.mp (gfun_bound R hR b hiv t ht x v c hc a y)).1 (not_le.mpr hy)

lemma G_mono (R : RiskMDP 𝕏 𝔸) (hR : R.Standing) (b : ℕ → ℝ) (hiv : A213iv R.toBorelMDP b)
    (t : ℕ) (ht : 1 ≤ t) (l : ProbabilityMeasure 𝔸) (v₁ v₂ : 𝕏 → ℝ) (h1 : IsLinf v₁)
    (h2 : IsLinf v₂) (h : v₁ ≤ v₂) (x : 𝕏) : G R t l v₁ x ≤ G R t l v₂ x := by
  refine (hR.risk.2 t ht x).2.2.1 _ _ (lawG_inPb R hR b hiv t ht x l v₁ h1)
    (lawG_inPb R hR b hiv t ht x l v₂ h2) (fun r => ?_)
  refine Lg_mono _ _ (kappa_meas R hR t ht x) _ _ (gfun_meas R hR t ht x v₁ h1.1)
    (gfun_meas R hR t ht x v₂ h2.1) (fun a y => ?_) r
  unfold gfun
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (h y) hR.γ_nonneg)

lemma G_shift (R : RiskMDP 𝕏 𝔸) (hR : R.Standing) (t : ℕ) (ht : 1 ≤ t)
    (l : ProbabilityMeasure 𝔸) (a : ℝ) (v : 𝕏 → ℝ) (hv : Measurable v) (x : 𝕏)
    (hP : InPb (lawG R t x l v)) :
    G R t l (fun y => a + v y) x = ((R.γ * a : ℝ) : EReal) + G R t l v x := by
  have e : lawG R t x l (fun y => a + v y) = (lawG R t x l v).map (fun r => r + R.γ * a) := by
    rw [lawG_eq, lawG_eq, ← Lg_shift _ _ (kappa_meas R hR t ht x) _ (gfun_meas R hR t ht x v hv)]
    congr 1
    funext a' y; unfold gfun; ring
  unfold G
  rw [e, (hR.risk.2 t ht x).2.1 _ hP, add_comm]

lemma isLinf_shift (a : ℝ) (v : 𝕏 → ℝ) (hv : IsLinf v) : IsLinf (fun y => a + v y) := by
  obtain ⟨c, hc⟩ := hv.2
  exact ⟨hv.1.const_add a, |a| + c, fun y => (abs_add_le _ _).trans (by linarith [hc y])⟩

/-! H0 -/

lemma lawH0_meas (R : RiskMDP 𝕏 𝔸) (v : 𝕏 → ℝ) (hv : Measurable v) :
    Measurable (fun y => R.γ * v y) := hv.const_mul _

lemma lawH0_null (R : RiskMDP 𝕏 𝔸) (v : 𝕏 → ℝ) (hv : Measurable v) {S : Set ℝ}
    (hS : MeasurableSet S) (h : ∀ y, R.γ * v y ∉ S) : lawH0 R v S = 0 := by
  unfold lawH0
  rw [Measure.map_apply (lawH0_meas R v hv) hS]
  have : (fun y => R.γ * v y) ⁻¹' S = ∅ := by ext y; simpa using h y
  simp [this]

lemma H0_bound (R : RiskMDP 𝕏 𝔸) (hR : R.Standing) (v : 𝕏 → ℝ) (c : ℝ) (hc : ∀ y, |v y| ≤ c)
    (y : 𝕏) : |R.γ * v y| ≤ R.γ * c := by
  rw [abs_mul, abs_of_nonneg hR.γ_nonneg]
  exact mul_le_mul_of_nonneg_left (hc y) hR.γ_nonneg

lemma lawH0_inPb (R : RiskMDP 𝕏 𝔸) (hR : R.Standing) (v : 𝕏 → ℝ) (hv : IsLinf v) :
    InPb (lawH0 R v) := by
  obtain ⟨c, hc⟩ := hv.2
  haveI : IsProbabilityMeasure (lawH0 R v) :=
    Measure.isProbabilityMeasure_map (lawH0_meas R v hv.1).aemeasurable
  refine inPb_of_null (R.γ * c) (lawH0_null R v hv.1 measurableSet_Icc.compl ?_)
  intro y hy
  exact hy (abs_le.mp (H0_bound R hR v c hc y))

lemma H0_mono (R : RiskMDP 𝕏 𝔸) (hR : R.Standing) (v₁ v₂ : 𝕏 → ℝ) (h1 : IsLinf v₁)
    (h2 : IsLinf v₂) (h : v₁ ≤ v₂) : H0 R v₁ ≤ H0 R v₂ := by
  refine hR.risk.1.2.2.1 _ _ (lawH0_inPb R hR v₁ h1) (lawH0_inPb R hR v₂ h2) (fun r => ?_)
  unfold lawH0
  rw [Measure.map_apply (lawH0_meas R v₁ h1.1) measurableSet_Iic,
    Measure.map_apply (lawH0_meas R v₂ h2.1) measurableSet_Iic]
  refine measure_mono ?_
  intro y hy; simp only [mem_preimage, mem_Iic] at hy ⊢
  exact (mul_le_mul_of_nonneg_left (h y) hR.γ_nonneg).trans hy

lemma H0_shift (R : RiskMDP 𝕏 𝔸) (hR : R.Standing) (a : ℝ) (v : 𝕏 → ℝ) (hv : IsLinf v) :
    H0 R (fun y => a + v y) = ((R.γ * a : ℝ) : EReal) + H0 R v := by
  have e : lawH0 R (fun y => a + v y) = (lawH0 R v).map (fun r => r + R.γ * a) := by
    unfold lawH0
    rw [Measure.map_map (by fun_prop) (lawH0_meas R v hv.1)]
    congr 1
    funext y; simp only [Function.comp]; ring
  unfold H0
  rw [e, hR.risk.1.2.1 _ (lawH0_inPb R hR v hv), add_comm]

end mdp

end RDAux
namespace RDAux

lemma ereal_of_bounds {z : EReal} {lo hi : ℝ} (h1 : (lo:EReal) ≤ z) (h2 : z ≤ (hi:EReal)) :
    ∃ r : ℝ, z = (r:EReal) ∧ lo ≤ r ∧ r ≤ hi := by
  induction z using EReal.rec with
  | bot => exact absurd h1 (by simp)
  | coe r => exact ⟨r, rfl, EReal.coe_le_coe_iff.mp h1, EReal.coe_le_coe_iff.mp h2⟩
  | top => exact absurd h2 (by simp)

lemma ereal_tendsto_of_lip {u : ℕ → EReal} {a : EReal} (ha : a ≠ ⊥) {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0)) (h1 : ∀ n, a ≤ u n + (e n:EReal))
    (h2 : ∀ n, u n ≤ a + (e n : EReal)) : Tendsto u atTop (𝓝 a) := by
  induction a using EReal.rec with
  | bot => exact absurd rfl ha
  | top =>
    have : u = fun _ => ⊤ := by
      funext n
      by_contra hne
      exact absurd (top_le_iff.mp (h1 n)) (EReal.add_lt_top hne (EReal.coe_ne_top _)).ne
    rw [this]; exact tendsto_const_nhds
  | coe h =>
    have hb : ∀ n, u n ≠ ⊥ := fun n hn => by
      have := h1 n; rw [hn, EReal.bot_add] at this; simp at this
    have ht : ∀ n, u n ≠ ⊤ := fun n hn => by
      exact absurd (top_le_iff.mp (hn ▸ h2 n))
        (EReal.add_lt_top (EReal.coe_ne_top _) (EReal.coe_ne_top _)).ne
    have hu : ∀ n, u n = (((u n).toReal : ℝ) : EReal) := fun n => (EReal.coe_toReal (ht n) (hb n)).symm
    have hr : Tendsto (fun n => (u n).toReal) atTop (𝓝 h) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) he
      have a1 := h1 n; have a2 := h2 n
      rw [hu n, ← EReal.coe_add, EReal.coe_le_coe_iff] at a1 a2
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
    have := (continuous_coe_real_ereal.tendsto h).comp hr
    refine this.congr (fun n => (hu n).symm)

section two
variable {𝕏 𝔸 : Type*} [TopologicalSpace 𝕏] [MeasurableSpace 𝕏]
    [TopologicalSpace 𝔸] [MeasurableSpace 𝔸]

lemma lawG_meas (R : RiskMDP 𝕏 𝔸) (hR : R.Standing) (t : ℕ) (ht : 1 ≤ t) (v : 𝕏 → ℝ)
    (hv : Measurable v) :
    Measurable (fun p : 𝕏 × ProbabilityMeasure 𝔸 => lawG R t p.1 p.2 v) := by
  refine Measure.measurable_of_measurable_coe _ (fun S hS => ?_)
  have e : ∀ p : 𝕏 × ProbabilityMeasure 𝔸, lawG R t p.1 p.2 v S =
      ∫⁻ a, (R.P t p.1 a : Measure 𝕏) (gfun R t p.1 v a ⁻¹' S) ∂(p.2 : Measure 𝔸) := fun p => by
    rw [lawG_eq]
    exact Lg_apply _ _ (kappa_meas R hR t ht p.1) _ (gfun_meas R hR t ht p.1 v hv) hS
  simp_rw [e]
  let K' : ProbabilityTheory.Kernel (𝕏 × 𝔸) 𝕏 :=
    ⟨fun q => (R.P t q.1 q.2 : Measure 𝕏), measurable_subtype_coe.comp (hR.model.P_meas t ht)⟩
  haveI : ProbabilityTheory.IsMarkovKernel K' :=
    ⟨fun q => by show IsProbabilityMeasure ((R.P t q.1 q.2 : Measure 𝕏)); infer_instance⟩
  have hφ : Measurable (fun r : (𝕏 × 𝔸) × 𝕏 => R.C t r.1.1 r.1.2 r.2 + R.γ * v r.2) := by
    have h1 : Measurable (fun r : (𝕏 × 𝔸) × 𝕏 => R.C t r.1.1 r.1.2 r.2) :=
      (hR.model.C_meas t ht).comp
        (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
    exact h1.add ((hv.comp measurable_snd).const_mul _)
  have hf : Measurable (fun q : 𝕏 × 𝔸 => K' q (Prod.mk q ⁻¹'
      ((fun r : (𝕏 × 𝔸) × 𝕏 => R.C t r.1.1 r.1.2 r.2 + R.γ * v r.2) ⁻¹' S))) :=
    ProbabilityTheory.Kernel.measurable_kernel_prodMk_left (hφ hS)
  let κ2 : ProbabilityTheory.Kernel (𝕏 × ProbabilityMeasure 𝔸) 𝔸 :=
    ⟨fun p => (p.2 : Measure 𝔸), measurable_subtype_coe.comp measurable_snd⟩
  haveI : ProbabilityTheory.IsMarkovKernel κ2 :=
    ⟨fun p => by show IsProbabilityMeasure ((p.2 : Measure 𝔸)); infer_instance⟩
  exact Measurable.lintegral_kernel_prod_right' (κ := κ2)
    (f := fun r : (𝕏 × ProbabilityMeasure 𝔸) × 𝔸 => K' (r.1.1, r.2) (Prod.mk (r.1.1, r.2) ⁻¹'
      ((fun r : (𝕏 × 𝔸) × 𝕏 => R.C t r.1.1 r.1.2 r.2 + R.γ * v r.2) ⁻¹' S)))
    (hf.comp (measurable_fst.fst.prodMk measurable_snd))

lemma G_meas (R : RiskMDP 𝕏 𝔸) (hR : R.Standing) (b : ℕ → ℝ) (hiv : A213iv R.toBorelMDP b)
    (t : ℕ) (ht : 1 ≤ t) (v : 𝕏 → ℝ) (hv : IsLinf v) :
    Measurable (fun p : 𝕏 × ProbabilityMeasure 𝔸 => G R t p.2 v p.1) := by
  obtain ⟨c, hc⟩ := hv.2
  have hmem : ∀ p : 𝕏 × ProbabilityMeasure 𝔸, IsProbabilityMeasure (lawG R t p.1 p.2 v) ∧
      lawG R t p.1 p.2 v (Icc (-(b t + R.γ * c)) (b t + R.γ * c))ᶜ = 0 := fun p =>
    ⟨lawG_prob R hR t ht p.1 p.2 v hv.1, lawG_null R hR t ht p.1 p.2 v hv.1 measurableSet_Icc.compl
      (fun a y hy => hy (abs_le.mp (gfun_bound R hR b hiv t ht p.1 v c hc a y)))⟩
  have hF : Measurable (fun p : 𝕏 × ProbabilityMeasure 𝔸 => (⟨lawG R t p.1 p.2 v, hmem p⟩ :
      {μ : Measure ℝ // IsProbabilityMeasure μ ∧
        μ (Icc (-(b t + R.γ * c)) (b t + R.γ * c))ᶜ = 0})) :=
    (lawG_meas R hR t ht v hv.1).subtype_mk
  exact (hR.assumption_2_6.1 t ht _ isCompact_Icc).comp (measurable_fst.prodMk hF)

lemma H_meas (R : RiskMDP 𝕏 𝔸) (hR : R.Standing) (b : ℕ → ℝ) (hiv : A213iv R.toBorelMDP b)
    (t : ℕ) (ht : 1 ≤ t) (v : 𝕏 → ℝ) (hv : IsLinf v) (𝔭 : ℕ → 𝕏 → ProbabilityMeasure 𝔸)
    (h𝔭 : Measurable (𝔭 t)) : Measurable (fun x => H R 𝔭 t v x) :=
  (G_meas R hR b hiv t ht v hv).comp (measurable_id.prodMk h𝔭)

end two
end RDAux

open RDAux in
theorem solution {𝕏 𝔸 : Type*} [TopologicalSpace 𝕏] [PolishSpace 𝕏] [MeasurableSpace 𝕏] [BorelSpace 𝕏]
    [TopologicalSpace 𝔸] [PolishSpace 𝔸] [MeasurableSpace 𝔸] [BorelSpace 𝔸]
    (R : RiskMDP 𝕏 𝔸) (hR : R.Standing) (b : ℕ → ℝ) (hi : A213i R.toBorelMDP)
    (hiii : A213iii R.σ) (hiv : A213iv R.toBorelMDP b)
    (t : ℕ) (ht : 1 ≤ t) (v : 𝕏 → ℝ) (hv : IsLinf v) :
    Measurable (fun p : 𝕏 × ProbabilityMeasure 𝔸 => G R t p.2 v p.1) ∧
    ∀ 𝔭 ∈ MarkovPolicies R.toBorelMDP, Measurable (fun x => H R 𝔭 t v x) :=
  ⟨G_meas R hR b hiv t ht v hv, fun 𝔭 h𝔭 => H_meas R hR b hiv t ht v hv 𝔭 (h𝔭 t ht).1⟩
