-- Prove2me | solution 1 for ConsumerMenuComplexity.Independent.lemma_5_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:51:29.807874+00:00
-- url     : https://prove2.me/submissions/9101c671-1cc7-4960-a1fa-c70d93a9bf65

import Mathlib
import Definitions.hex_cf.hex_58.Def_ConsumerMenuComplexity_Independent_Basics
import Definitions.hex_15.hex_38.Def_ConsumerMenuComplexity_Independent_Transforms
import Theorems.hex_33.hex_fc.Thm_ConsumerMenuComplexity_Independent_supply_item_two_uniform
open MeasureTheory
open scoped NNReal ENNReal

namespace ConsumerMenuComplexity.Independent
namespace L54Aux
open Basics

section
variable {S : Set Option} {M : Mechanism}

lemma u_eq_u1 (hM : Admissible M) (v : TypeSpace) (h : M.q v 1 = 0) :
    utility M v = utility M (typeAt (v 0) 0) := by
  have h1 := ic_option hM v (typeAt (v 0) 0)
  have h2 := ic_option hM (typeAt (v 0) 0) v
  rw [optionUtility_eq] at h1 h2
  have e1 := utility_eq M v
  have e2 := utility_eq M (typeAt (v 0) 0)
  simp only [selected, typeAt_zero, typeAt_one, NNReal.coe_zero, mul_zero, add_zero] at h1 h2 e2
  have hq := q_nonneg hM (typeAt (v 0) 0) 1
  have hv1 : (0:ℝ) ≤ v 1 := (v 1).2
  rw [h] at e1
  apply le_antisymm
  · linarith
  · nlinarith

lemma d_bounds (hM : Admissible M) : 0 ≤ freeProbability M ∧ freeProbability M ≤ 1 := by
  refine ⟨utility_nonneg hM _, ?_⟩
  have := utility_le hM (typeAt 0 1)
  simpa [freeProbability] using this

lemma u_le_dv1 (hM : Admissible M) (v : TypeSpace) (hq0 : M.q v 0 = 0) (hv1 : (v 1 : ℝ) ≤ 1) :
    utility M v ≤ freeProbability M * v 1 := by
  have h1 := ic_option hM v (typeAt 0 1)
  rw [optionUtility_eq] at h1
  simp only [selected, typeAt_zero, typeAt_one, NNReal.coe_zero, NNReal.coe_one, mul_zero,
    mul_one, zero_add] at h1
  have h1' : M.q v 1 - M.s v ≤ freeProbability M := h1
  have e1 := utility_eq M v
  rw [hq0, zero_mul, zero_add] at e1
  have hs := s_nonneg hM v
  have hv0 : (0:ℝ) ≤ v 1 := (v 1).2
  rw [e1]
  nlinarith [mul_nonneg hs (sub_nonneg.2 hv1), mul_nonneg (sub_nonneg.2 h1') hv0]

lemma u_le_max (hM : Admissible M) (hsel : Selects S M) (hsingle : OnlySingleItem S)
    (v : TypeSpace) (hv1 : (v 1 : ℝ) ≤ 1) :
    utility M v ≤ max (utility M (typeAt (v 0) 0)) (freeProbability M * v 1) := by
  rcases hsingle _ (hsel v).1 with h | h
  · exact le_max_of_le_right (u_le_dv1 hM v h hv1)
  · exact le_of_eq_of_le (u_eq_u1 hM v h) (le_max_left _ _)

lemma freeChoice_cases (v : TypeSpace) :
    (freeChoice M v = selected M v ∧ M.q v 1 = 0 ∧
        freeProbability M * v 1 ≤ utility M (typeAt (v 0) 0)) ∨
    (freeChoice M v = option (M.q (typeAt (v 0) 0) 0) 0 (M.s (typeAt (v 0) 0)) ∧
        freeProbability M * v 1 < utility M (typeAt (v 0) 0) ∧
        ¬ (M.q v 1 = 0 ∧ utility M v = utility M (typeAt (v 0) 0) ∧
          freeProbability M * v 1 ≤ utility M (typeAt (v 0) 0))) ∨
    (freeChoice M v = option 0 (freeProbability M) 0 ∧
        utility M (typeAt (v 0) 0) ≤ freeProbability M * v 1) := by
  unfold freeChoice
  simp only
  split_ifs with h1 h2
  · exact Or.inl ⟨rfl, h1.1, h1.2.2⟩
  · exact Or.inr (Or.inl ⟨rfl, h2, h1⟩)
  · exact Or.inr (Or.inr ⟨rfl, not_lt.1 h2⟩)

lemma madeFree_utility (hM : Admissible M) (v : TypeSpace) :
    utility (madeFree M) v = max (utility M (typeAt (v 0) 0)) (freeProbability M * v 1) := by
  have e : utility (madeFree M) v = (freeChoice M v).1 0 * (v 0 : ℝ) +
      (freeChoice M v).1 1 * (v 1 : ℝ) - (freeChoice M v).2 := utility_eq _ _
  rw [e]
  rcases freeChoice_cases (M := M) v with ⟨hc, h1, h2⟩ | ⟨hc, h1, -⟩ | ⟨hc, h1⟩
  · rw [hc, max_eq_left h2, ← u_eq_u1 hM v h1, utility_eq]; rfl
  · rw [hc, max_eq_left h1.le, utility_eq]
    simp [option]
  · rw [hc, max_eq_right h1]
    simp [option]

lemma itemOne_le (hM : Admissible M) (hsel : Selects S M) (hS : ValidMenu S)
    (o : Option) (ho : o ∈ S) (h1 : o.1 1 = 0) (v : TypeSpace) :
    optionUtility o v ≤ utility M (typeAt (v 0) 0) := by
  have := (hsel (typeAt (v 0) 0)).2 o ho
  have e : optionUtility o v = optionUtility o (typeAt (v 0) 0) := by
    simp [optionUtility_eq, h1]
  rw [e]; exact this

lemma validMenu_free (hM : Admissible M) (hS : ValidMenu S) : ValidMenu (freeMenu S M) := by
  have hd := d_bounds hM
  refine ⟨Or.inl ⟨hS.1, by simp [nullOption, option]⟩, ?_⟩
  rintro o (⟨ho, _⟩ | ho)
  · exact hS.2 o ho
  · rw [Set.mem_singleton_iff] at ho; subst ho
    refine ⟨fun i => ?_, ?_, ?_⟩
    · fin_cases i <;> simp [option, hd.1, hd.2]
    · simp [option, hd.2]
    · simp [option]

lemma structured_free (hM : Admissible M) (hsingle : OnlySingleItem S) :
    Structured (freeMenu S M) (freeProbability M) := by
  have hd := d_bounds hM
  refine ⟨hd.1, hd.2, ?_, Or.inr rfl, ?_⟩
  · rintro o (⟨ho, _⟩ | ho)
    · exact hsingle o ho
    · rw [Set.mem_singleton_iff] at ho; subst ho; left; simp [option]
  · rintro o (⟨_, h⟩ | ho) hne
    · exact absurd h hne
    · exact ho

lemma selects_free (hM : Admissible M) (hS : ValidMenu S) (hsel : Selects S M)
    (hsingle : OnlySingleItem S) : Selects (freeMenu S M) (madeFree M) := by
  intro v
  have hsv : selected (madeFree M) v = freeChoice M v := rfl
  have hu := madeFree_utility hM v
  refine ⟨?_, ?_⟩
  · rw [hsv]
    rcases freeChoice_cases (M := M) v with ⟨hc, h1, -⟩ | ⟨hc, h1, -⟩ | ⟨hc, -⟩
    · rw [hc]; exact Or.inl ⟨(hsel v).1, h1⟩
    · rw [hc]
      have hd := d_bounds hM
      have hfb : 0 ≤ freeProbability M * v 1 := mul_nonneg hd.1 (v 1).2
      have hq1 : M.q (typeAt (v 0) 0) 1 = 0 := by
        rcases hsingle _ (hsel (typeAt (v 0) 0)).1 with h | h
        · exfalso
          have e := utility_eq M (typeAt (v 0) 0)
          have : (selected M (typeAt (v 0) 0)).1 0 = M.q (typeAt (v 0) 0) 0 := rfl
          rw [this] at h
          simp only [typeAt_zero, typeAt_one, NNReal.coe_zero, mul_zero, add_zero, h,
            zero_mul, zero_sub] at e
          linarith [s_nonneg hM (typeAt (v 0) 0)]
        · exact h
      have heq : option (M.q (typeAt (v 0) 0) 0) 0 (M.s (typeAt (v 0) 0)) =
          selected M (typeAt (v 0) 0) := by
        refine Prod.ext ?_ rfl
        funext i; fin_cases i
        · rfl
        · simp [option, selected, hq1]
      refine Or.inl ⟨?_, ?_⟩
      · rw [heq]; exact (hsel _).1
      · simp [option]
    · rw [hc]; exact Or.inr rfl
  · rintro o (⟨ho, h1⟩ | ho)
    · rw [hu]; exact le_max_of_le_left (itemOne_le hM hsel hS o ho h1 v)
    · rw [Set.mem_singleton_iff] at ho; subst ho
      rw [hu]; apply le_max_of_le_right
      simp [optionUtility_eq, option]

lemma measurable_vec2 {f : TypeSpace → ℝ} (hf : Measurable f) :
    Measurable (fun v => (![f v, 0] : Fin 2 → ℝ)) := by
  apply measurable_pi_lambda
  intro i; fin_cases i
  · simpa using hf
  · simpa using measurable_const

lemma measurable_freeChoice (hM : Admissible M) : Measurable (freeChoice M) := by
  have hA : Measurable (fun v : TypeSpace => typeAt (v 0) 0) :=
    measurable_typeAt.comp (f := fun v : TypeSpace => (v 0, (0:ℝ≥0)))
      ((measurable_pi_apply 0).prodMk measurable_const)
  have hu := measurable_utility hM
  have hq := hM.2.2.2.2.2.1
  have hs := hM.2.2.2.2.2.2
  have hq0 := measurable_q hM 0
  have hq1 := measurable_q hM 1
  have hv1 : Measurable (fun v : TypeSpace => (v 1 : ℝ)) :=
    measurable_subtype_coe.comp (measurable_pi_apply 1)
  unfold freeChoice
  simp only
  refine Measurable.ite ?_ (hq.prodMk hs) (Measurable.ite ?_ ?_ measurable_const)
  · refine (measurableSet_eq_fun hq1 measurable_const).inter
      ((measurableSet_eq_fun hu (hu.comp hA)).inter ?_)
    exact measurableSet_le (measurable_const.mul hv1) (hu.comp hA)
  · exact measurableSet_lt (measurable_const.mul hv1) (hu.comp hA)
  · exact (measurable_vec2 (hq0.comp hA)).prodMk (hs.comp hA)

end
end L54Aux
end ConsumerMenuComplexity.Independent

namespace ConsumerMenuComplexity.Independent
namespace L54Aux
open Basics

lemma ae_le_one (D₁ : Measure ℝ≥0) :
    ∀ᵐ v ∂(productLaw D₁ uniformLaw), ((v 1 : ℝ≥0) : ℝ) ≤ 1 := by
  haveI := uniformLaw_isProb
  rw [ae_iff]
  have hms : MeasurableSet {v : TypeSpace | ¬ ((v 1 : ℝ≥0) : ℝ) ≤ 1} := by
    have : Measurable (fun v : TypeSpace => ((v 1 : ℝ≥0) : ℝ)) :=
      measurable_subtype_coe.comp (measurable_pi_apply 1)
    exact (measurableSet_le this measurable_const).compl
  unfold productLaw
  rw [Measure.map_apply measurable_typeAt hms]
  have hpre : (fun p : ℝ≥0 × ℝ≥0 => typeAt p.1 p.2) ⁻¹' {v : TypeSpace | ¬ ((v 1 : ℝ≥0) : ℝ) ≤ 1}
      = Set.univ ×ˢ {b : ℝ≥0 | ¬ (b : ℝ) ≤ 1} := by
    ext p; simp
  rw [hpre, Measure.prod_prod]
  have : uniformLaw {b : ℝ≥0 | ¬ (b : ℝ) ≤ 1} = 0 := by
    unfold uniformLaw
    rw [Measure.map_apply measurable_real_toNNReal]
    · rw [Measure.restrict_apply]
      · convert measure_empty (μ := (volume : Measure ℝ))
        ext x
        constructor
        · rintro ⟨h1, h2⟩
          have h1' : ¬ ((x.toNNReal : ℝ) ≤ 1) := h1
          rw [Real.coe_toNNReal'] at h1'
          exact absurd (max_le h2.2.le zero_le_one) h1'
        · intro h; exact h.elim
      · exact measurable_real_toNNReal (measurableSet_le measurable_subtype_coe
          measurable_const).compl
    · exact (measurableSet_le measurable_subtype_coe measurable_const).compl
  rw [this, mul_zero]

end L54Aux
end ConsumerMenuComplexity.Independent

open ConsumerMenuComplexity.Independent ConsumerMenuComplexity.Independent.Basics
  ConsumerMenuComplexity.Independent.L54Aux

theorem solution (D₁ : Measure ℝ≥0) [IsProbabilityMeasure D₁]
    (c : ℝ) (hc : 0 < c ∧ c < 1) (S : Set ConsumerMenuComplexity.Independent.Option)
    (M : Mechanism)
    (hS : ValidMenu S) (hM : Admissible M) (hchoice : Selects S M)
    (hsingle : OnlySingleItem S) :
    Admissible (madeFree M) ∧ Selects (freeMenu S M) (madeFree M) ∧
    Structured (freeMenu S M) (freeProbability M) ∧
    lagrangian (productLaw D₁ uniformLaw) ![1, c] M ≤
      lagrangian (productLaw D₁ uniformLaw) ![1, c] (madeFree M) ∧
    (∀ i, supply (productLaw D₁ uniformLaw) (madeFree M) i ≤
      supply (productLaw D₁ uniformLaw) M i) := by
  haveI := uniformLaw_isProb
  have hsel' := selects_free hM hS hchoice hsingle
  have hfc := measurable_freeChoice hM
  have hM' : Admissible (madeFree M) :=
    admissible_of_selects (validMenu_free hM hS) hsel' (measurable_fst.comp hfc)
      (measurable_snd.comp hfc)
  set μ := productLaw D₁ uniformLaw with hμ
  have hae := ae_le_one D₁
  have hint : ∀ (N : Mechanism), Admissible N → ∀ i, Integrable (fun v => N.q v i) μ := by
    intro N hN i
    refine Integrable.of_bound (measurable_q hN i).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [q_nonneg hN v i], q_le_one hN v i⟩
  -- item 1
  have hs0 : supply μ (madeFree M) 0 ≤ supply μ M 0 := by
    apply integral_mono_ae (hint _ hM' 0) (hint _ hM 0)
    filter_upwards [hae] with v hv
    have hq : (madeFree M).q v 0 = (freeChoice M v).1 0 := rfl
    rw [hq]
    rcases freeChoice_cases (M := M) v with ⟨hc', -, -⟩ | ⟨-, h1, h2⟩ | ⟨hc', -⟩
    · rw [hc']; exact le_rfl
    · exfalso
      by_cases hq1 : M.q v 1 = 0
      · exact h2 ⟨hq1, u_eq_u1 hM v hq1, h1.le⟩
      · have hq0 : M.q v 0 = 0 := by
          rcases hsingle _ (hchoice v).1 with h | h
          · exact h
          · exact absurd h hq1
        have hle := u_le_dv1 hM v hq0 hv
        have hmono := utility_mono1 hM (v 0) (b := 0) (b' := v 1) (by positivity)
        rw [typeAt_eta] at hmono
        linarith
    · rw [hc']; simp [option, q_nonneg hM v 0]
  -- item 2
  have hs1 : supply μ (madeFree M) 1 = supply μ M 1 := by
    rw [(supply_item_two_uniform D₁ (madeFree M) hM').2, (supply_item_two_uniform D₁ M hM).2]
    congr 1; funext a
    have hd := d_bounds hM
    have e1 := madeFree_utility hM (typeAt a 1)
    have e0 := madeFree_utility hM (typeAt a 0)
    simp only [typeAt_zero, typeAt_one, NNReal.coe_one, NNReal.coe_zero, mul_one,
      mul_zero] at e1 e0
    rw [e1, e0, max_eq_left (utility_nonneg hM _)]
    have hu1 : utility M (typeAt a 1) = max (utility M (typeAt a 0)) (freeProbability M) := by
      apply le_antisymm
      · have := u_le_max hM hchoice hsingle (typeAt a 1) (by simp)
        simpa using this
      · apply max_le (utility_mono1 hM a (b := 0) (b' := 1) (by positivity))
        have h := ic_option hM (typeAt 0 1) (typeAt a 1)
        rw [optionUtility_eq] at h
        have e := utility_eq M (typeAt 0 1)
        simp only [selected, typeAt_zero, typeAt_one, NNReal.coe_zero, NNReal.coe_one,
          mul_zero, mul_one, zero_add] at h e
        have : 0 ≤ M.q (typeAt 0 1) 0 * (a : ℝ) := mul_nonneg (q_nonneg hM _ _) a.2
        show utility M (typeAt 0 1) ≤ _
        linarith
    rw [hu1]
  -- expected utility
  have hEU : expectedUtility μ M ≤ expectedUtility μ (madeFree M) := by
    unfold expectedUtility
    apply EReal.coe_ennreal_le_coe_ennreal_iff.2
    apply lintegral_mono_ae
    filter_upwards [hae] with v hv
    apply ENNReal.ofReal_le_ofReal
    rw [madeFree_utility hM v]
    exact u_le_max hM hchoice hsingle v hv
  refine ⟨hM', hsel', structured_free hM hsingle, ?_, ?_⟩
  · unfold lagrangian
    apply EReal.sub_le_sub hEU
    apply EReal.coe_le_coe_iff.2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    rw [hs1]; linarith
  · intro i; fin_cases i
    · exact hs0
    · exact hs1.le
