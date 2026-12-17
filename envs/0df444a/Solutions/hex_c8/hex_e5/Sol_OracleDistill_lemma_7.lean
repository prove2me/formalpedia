-- Prove2me | solution 1 for OracleDistill.lemma_7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:09:06.766489+00:00
-- url     : https://prove2.me/submissions/20d7e052-11ed-4805-a10a-310958bcb365

import Mathlib
import Definitions.hex_84.hex_4d.Def_OracleDistill_Entropy

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

open OracleDistill
attribute [local instance] Classical.propDecidable

namespace A8Lemma7

/-- The real-valued binary relative entropy in bits, the value of `klB a b` for `0 < b ≤ a ≤ 1`. -/
noncomputable def f (a b : ℝ) : ℝ :=
  a * Real.logb 2 (a / b) + (1 - a) * Real.logb 2 ((1 - a) / (1 - b))

lemma klB_eq {a b : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (hb0 : 0 < b) (hba : b ≤ a) :
    klB a b = ((f a b : ℝ) : EReal) := by
  unfold klB klTerm f
  rw [if_neg ha0.ne', if_neg hb0.ne']
  by_cases h1 : 1 - a = 0
  · rw [if_pos h1, h1]
    simp
  · have h2 : 1 - b ≠ 0 := by
      intro h
      apply h1
      linarith
    rw [if_neg h1, if_neg h2]
    exact (EReal.coe_add _ _).symm

lemma f_self {a : ℝ} (ha0 : 0 < a) : f a a = 0 := by
  unfold f
  rw [div_self ha0.ne', Real.logb_one, mul_zero, zero_add]
  by_cases h1 : 1 - a = 0
  · rw [h1, zero_mul]
  · rw [div_self h1, Real.logb_one, mul_zero]

lemma f_continuousOn {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    ContinuousOn (f a) (Set.Ioc 0 a) := by
  have h1 : ContinuousOn (fun b : ℝ => a * Real.logb 2 (a / b)) (Set.Ioc 0 a) := by
    apply ContinuousOn.mul continuousOn_const
    intro x hx
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.comp (g := Real.logb 2) (f := fun b : ℝ => a / b)
    · exact Real.continuousAt_logb (div_pos ha0 hx.1).ne'
    · exact continuousAt_const.div continuousAt_id hx.1.ne'
  rcases eq_or_lt_of_le ha1 with rfl | ha1'
  · have : f 1 = fun b : ℝ => 1 * Real.logb 2 (1 / b) := by
      funext b
      simp [f]
    rw [this]
    exact h1
  · have h2 : ContinuousOn (fun b : ℝ => (1 - a) * Real.logb 2 ((1 - a) / (1 - b)))
        (Set.Ioc 0 a) := by
      apply ContinuousOn.mul continuousOn_const
      intro x hx
      have hx1 : 1 - x ≠ 0 := by
        have := hx.2
        intro h
        linarith
      apply ContinuousAt.continuousWithinAt
      apply ContinuousAt.comp (g := Real.logb 2) (f := fun b : ℝ => (1 - a) / (1 - b))
      · apply Real.continuousAt_logb
        apply div_ne_zero
        · linarith
        · exact hx1
      · exact continuousAt_const.div (continuousAt_const.sub continuousAt_id) hx1
    exact h1.add h2

lemma f_strictAntiOn {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    StrictAntiOn (f a) (Set.Ioc 0 a) := by
  intro b1 hb1 b2 hb2 h12
  obtain ⟨hb1pos, hb1a⟩ := hb1
  obtain ⟨hb2pos, hb2a⟩ := hb2
  have hL : 0 < Real.log 2 := Real.log_pos one_lt_two
  rcases eq_or_lt_of_le ha1 with rfl | ha1'
  · simp only [f, sub_self, zero_mul, add_zero, one_mul]
    apply Real.logb_lt_logb one_lt_two (by positivity)
    exact one_div_lt_one_div_of_lt hb1pos h12
  · have h1b1 : 0 < 1 - b1 := by linarith
    have h1b2 : 0 < 1 - b2 := by linarith
    have h1a : 0 < 1 - a := by linarith
    simp only [f, Real.logb]
    rw [Real.log_div ha0.ne' hb1pos.ne', Real.log_div ha0.ne' hb2pos.ne',
      Real.log_div h1a.ne' h1b1.ne', Real.log_div h1a.ne' h1b2.ne']
    have key1 : (b2 - b1) / b2 < Real.log b2 - Real.log b1 := by
      have hne : b1 / b2 ≠ 1 := by
        intro h
        rw [div_eq_one_iff_eq hb2pos.ne'] at h
        linarith
      have h := Real.log_lt_sub_one_of_pos (div_pos hb1pos hb2pos) hne
      rw [Real.log_div hb1pos.ne' hb2pos.ne'] at h
      have e : b1 / b2 - 1 = -((b2 - b1) / b2) := by
        field_simp
        ring
      linarith
    have key2 : Real.log (1 - b1) - Real.log (1 - b2) < (b2 - b1) / (1 - b2) := by
      have hne : (1 - b1) / (1 - b2) ≠ 1 := by
        intro h
        rw [div_eq_one_iff_eq h1b2.ne'] at h
        linarith
      have h := Real.log_lt_sub_one_of_pos (div_pos h1b1 h1b2) hne
      rw [Real.log_div h1b1.ne' h1b2.ne'] at h
      have e : (1 - b1) / (1 - b2) - 1 = (b2 - b1) / (1 - b2) := by
        field_simp
        ring
      linarith
    have key3 : (1 - a) * ((b2 - b1) / (1 - b2)) ≤ a * ((b2 - b1) / b2) := by
      rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ h1b2 hb2pos]
      nlinarith [mul_nonneg (sub_nonneg.mpr h12.le) (sub_nonneg.mpr hb2a)]
    have hmain : a * (Real.log a - Real.log b2) + (1 - a) * (Real.log (1 - a) - Real.log (1 - b2)) <
        a * (Real.log a - Real.log b1) + (1 - a) * (Real.log (1 - a) - Real.log (1 - b1)) := by
      nlinarith [mul_lt_mul_of_pos_left key1 ha0, mul_le_mul_of_nonneg_left key2.le h1a.le]
    have e : ∀ x y : ℝ, a * (x / Real.log 2) + (1 - a) * (y / Real.log 2) =
        (a * x + (1 - a) * y) / Real.log 2 := by
      intro x y
      ring
    rw [e, e]
    exact div_lt_div_of_pos_right hmain hL

lemma f_tendsto {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) : Tendsto (f a) (𝓝[>] 0) atTop := by
  have h1 : Tendsto (fun b : ℝ => a * Real.logb 2 (a / b)) (𝓝[>] 0) atTop := by
    have hdiv : Tendsto (fun b : ℝ => a / b) (𝓝[>] 0) atTop := by
      have := (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop ha0
      simpa [div_eq_mul_inv] using this
    exact ((Real.tendsto_logb_atTop one_lt_two).comp hdiv).const_mul_atTop ha0
  have h2 : Tendsto (fun b : ℝ => (1 - a) * Real.logb 2 ((1 - a) / (1 - b))) (𝓝[>] 0)
      (𝓝 ((1 - a) * Real.logb 2 ((1 - a) / (1 - 0)))) := by
    rcases eq_or_lt_of_le ha1 with rfl | ha1'
    · simp
    · apply Tendsto.mono_left _ nhdsWithin_le_nhds
      apply Tendsto.const_mul
      apply ContinuousAt.tendsto
      apply ContinuousAt.comp (g := Real.logb 2) (f := fun b : ℝ => (1 - a) / (1 - b))
      · apply Real.continuousAt_logb
        apply div_ne_zero
        · linarith
        · norm_num
      · exact continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by norm_num)
  exact h1.atTop_add h2

end A8Lemma7

open A8Lemma7 in
/-- **Lemma 7** (Monotonicity of the binary relative entropy; arXiv:2609.31596v1, Lemma 7, p. 32).
For any `a ∈ (0, 1]`: (i) `D(a‖b)` is continuous and strictly decreasing in `b` on `(0, a]`,
(ii) `D(a‖a) = 0` and `D(a‖b) → ∞` as `b → 0+`, (iii) for every `t > 0` there is a unique
`b* ∈ (0, a)` with `D(a‖b*) = t`, (iv) for this `b*`, a given `b ∈ (0, a)` satisfies `D(a‖b) > t`
if and only if `b < b*`. (`D` in bits with values in `[0, +∞]`, `0 log 0 = 0`.) -/
theorem solution (a : ℝ) (ha0 : 0 < a) (ha1 : a ≤ 1) :
    (ContinuousOn (fun b => klB a b) (Set.Ioc 0 a) ∧
      StrictAntiOn (fun b => klB a b) (Set.Ioc 0 a)) ∧
    (klB a a = 0 ∧ Tendsto (fun b => klB a b) (𝓝[>] 0) (𝓝 ⊤)) ∧
    (∀ t : ℝ, 0 < t → ∃! b : ℝ, b ∈ Set.Ioo 0 a ∧ klB a b = (t : EReal)) ∧
    (∀ t : ℝ, 0 < t → ∀ bs ∈ Set.Ioo 0 a, klB a bs = (t : EReal) →
      ∀ b ∈ Set.Ioo 0 a, ((t : EReal) < klB a b ↔ b < bs)) := by
  have heq : Set.EqOn (fun b => klB a b) (fun b => ((f a b : ℝ) : EReal)) (Set.Ioc 0 a) :=
    fun b hb => klB_eq ha0 ha1 hb.1 hb.2
  have hcont : ContinuousOn (f a) (Set.Ioc 0 a) := f_continuousOn ha0 ha1
  have hanti : StrictAntiOn (f a) (Set.Ioc 0 a) := f_strictAntiOn ha0 ha1
  have hantiE : StrictAntiOn (fun b => klB a b) (Set.Ioc 0 a) := by
    intro x hx y hy hxy
    rw [heq hx, heq hy]
    exact EReal.coe_lt_coe_iff.mpr (hanti hx hy hxy)
  refine ⟨⟨?_, hantiE⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact (continuous_coe_real_ereal.comp_continuousOn hcont).congr heq
  · rw [klB_eq ha0 ha1 ha0 le_rfl, f_self ha0]
    rfl
  · have hev : (fun b => ((f a b : ℝ) : EReal)) =ᶠ[𝓝[>] 0] (fun b => klB a b) := by
      filter_upwards [Ioo_mem_nhdsGT ha0] with b hb
      exact (klB_eq ha0 ha1 hb.1 hb.2.le).symm
    exact (EReal.tendsto_coe_nhds_top_iff.mpr (f_tendsto ha0 ha1)).congr' hev
  · intro t ht
    obtain ⟨b0, hb0t, hb0mem⟩ : ∃ b0, t < f a b0 ∧ b0 ∈ Set.Ioo 0 a :=
      (((f_tendsto ha0 ha1).eventually_gt_atTop t).and (Ioo_mem_nhdsGT ha0)).exists
    have hsub : Set.Icc b0 a ⊆ Set.Ioc 0 a := fun x hx => ⟨hb0mem.1.trans_le hx.1, hx.2⟩
    have hmem : t ∈ Set.Icc (f a a) (f a b0) := ⟨by rw [f_self ha0]; exact ht.le, hb0t.le⟩
    obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' hb0mem.2.le (hcont.mono hsub) hmem
    have hca : c ≠ a := by
      rintro rfl
      rw [f_self ha0] at hfc
      linarith
    have hcmem : c ∈ Set.Ioo 0 a := ⟨hb0mem.1.trans_le hc.1, lt_of_le_of_ne hc.2 hca⟩
    refine ⟨c, ⟨hcmem, ?_⟩, ?_⟩
    · rw [klB_eq ha0 ha1 hcmem.1 hcmem.2.le, hfc]
    · rintro y ⟨hy, hyt⟩
      apply hantiE.injOn ⟨hy.1, hy.2.le⟩ ⟨hcmem.1, hcmem.2.le⟩
      show klB a y = klB a c
      rw [hyt, klB_eq ha0 ha1 hcmem.1 hcmem.2.le, hfc]
  · intro t ht bs hbs hbst b hb
    rw [← hbst]
    exact hantiE.lt_iff_gt ⟨hbs.1, hbs.2.le⟩ ⟨hb.1, hb.2.le⟩
