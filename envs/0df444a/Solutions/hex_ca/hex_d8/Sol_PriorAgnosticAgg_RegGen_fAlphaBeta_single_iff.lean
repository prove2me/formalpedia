-- Prove2me | solution 1 for PriorAgnosticAgg.RegGen_fAlphaBeta_single_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T14:01:21.181659+00:00
-- url     : https://prove2.me/submissions/168ba2f0-6f64-4ed6-8db7-9dabd7aa42af

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Definitions.hex_99.hex_c5.Def_PriorAgnosticAgg_fAlphaBeta
import Theorems.hex_5e.hex_71.Thm_PriorAgnosticAgg_RegGen_multiplier_certificate_two
import Theorems.hex_ef.hex_60.Thm_PriorAgnosticAgg_RegGen_ge_diag
import Theorems.hex_79.hex_fa.Thm_PriorAgnosticAgg_RegGen_diag_band
import Theorems.hex_dd.hex_c1.Thm_PriorAgnosticAgg_RegGen_extremized_pool_iff_all
import Theorems.hex_32.hex_dc.Thm_PriorAgnosticAgg_RegGen_fAlphaBeta_gt_quarter
import Theorems.hex_b0.hex_31.Thm_PriorAgnosticAgg_Reg_relabel_eq

universe u

namespace PriorAgnosticAgg

namespace FABs

/-- the boundary-corrected one-expert profile `g_α`. -/
noncomputable def g (α x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else if 1 ≤ x then 1 else x ^ α / (x ^ α + (1 - x) ^ α)

/-- the special multiplier of the ignored expert. -/
noncomputable def s (x : ℝ) : ℝ := if x ≤ 0 then 2 else if 1 ≤ x then -2 else 0

lemma g_measurable (α : ℝ) : Measurable (g α) := by
  unfold g
  refine Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const ?_)
  fun_prop

lemma s_measurable : Measurable s := by
  unfold s
  exact Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const
      measurable_const)

/-- interior values: `g_α` is the extremized pool. -/
lemma g_inter {α x : ℝ} (h0 : 0 < x) (h1 : x < 1) : g α x = x ^ α / (x ^ α + (1 - x) ^ α) := by
  unfold g; rw [if_neg (by linarith), if_neg (by linarith)]

/-- range and band of `g_α` for `0 ≤ α ≤ 2`. -/
lemma g_band {α : ℝ} (a0 : 0 ≤ α) (a2 : α ≤ 2) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ g α x ∧ g α x ≤ 1 ∧ (g α x - x) ^ 2 ≤ (x - 1 / 2) ^ 2 := by
  rcases eq_or_lt_of_le hx.1 with h | h
  · subst h; unfold g; norm_num
  rcases eq_or_lt_of_le hx.2 with h' | h'
  · subst h'; unfold g; norm_num
  rw [g_inter h h']
  have hxa := Real.rpow_pos_of_pos h α
  have hya := Real.rpow_pos_of_pos (by linarith : (0:ℝ) < 1 - x) α
  have hd : 0 < x ^ α + (1 - x) ^ α := by linarith
  refine ⟨div_nonneg hxa.le hd.le, (div_le_one hd).2 (by linarith), ?_⟩
  have hmin := (RegGen_extremized_pool_iff_all.{0} α a0).2 a2
  have hb := RegGen_diag_band.{0} _ hmin.le x ⟨h, h'⟩
  simp only [show (x + x) / 2 = x by ring] at hb
  obtain ⟨b1, b2⟩ := hb
  set t := x ^ α / (x ^ α + (1 - x) ^ α)
  rcases le_total (1 / 2) x with hh | hh
  · rw [min_eq_left (by linarith)] at b1
    rw [max_eq_right (by linarith)] at b2
    nlinarith
  · rw [min_eq_right (by linarith)] at b1
    rw [max_eq_left (by linarith)] at b2
    nlinarith

/-- `f_{α,0}` agrees with `g_α` off the ignored expert's boundary. -/
lemma f_inter {α a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (hb0 : 0 < b) (hb1 : b < 1) :
    fAlphaBeta α 0 a b = g α a := by
  obtain ⟨a0, a1⟩ := ha
  unfold fAlphaBeta
  rcases eq_or_lt_of_le a0 with h | h
  · subst h
    rw [if_neg (by push Not; constructor <;> intro <;> linarith), if_pos (Or.inl le_rfl)]
    unfold g; simp
  rcases eq_or_lt_of_le a1 with h' | h'
  · subst h'
    rw [if_neg (by push Not; constructor <;> intro <;> linarith),
      if_neg (by push Not; constructor <;> linarith), if_pos (Or.inl le_rfl)]
    unfold g; norm_num
  rw [if_neg (by push Not; constructor <;> intro <;> linarith),
    if_neg (by push Not; constructor <;> linarith), if_neg (by push Not; constructor <;> linarith),
    g_inter h h', Real.rpow_zero, mul_one, Real.div_rpow (by linarith) h.le]
  have hxa := Real.rpow_pos_of_pos h α
  have hya := Real.rpow_pos_of_pos (by linarith : (0:ℝ) < 1 - a) α
  field_simp

/-- the pointwise certificate for `f_{α,0}`. -/
lemma cert {α : ℝ} (a0 : 0 ≤ α) (a2 : α ≤ 2) {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hb : b ∈ Set.Icc (0:ℝ) 1) :
    fAlphaBeta α 0 a b ^ 2 ≤ 1 / 4 - (1 - 2 * g α a) * a - s b * b ∧
    (1 - fAlphaBeta α 0 a b) ^ 2 ≤ 1 / 4 + (1 - 2 * g α a) * (1 - a) + s b * (1 - b) := by
  obtain ⟨g0, g1, gb⟩ := g_band a0 a2 ha
  obtain ⟨la, ua⟩ := ha; obtain ⟨lb, ub⟩ := hb
  rcases eq_or_lt_of_le lb with hb0 | hb0
  · -- b = 0
    subst hb0
    have es : s 0 = 2 := by unfold s; norm_num
    rw [es]
    rcases eq_or_lt_of_le ua with ha1 | ha1
    · subst ha1
      have eg : g α 1 = 1 := by unfold g; norm_num
      have ef : fAlphaBeta α 0 1 0 = 1 / 2 := by unfold fAlphaBeta; norm_num
      rw [eg, ef]; norm_num
    · have ef : fAlphaBeta α 0 a 0 = 0 := by
        unfold fAlphaBeta
        rw [if_neg (by push Not; constructor <;> intro <;> linarith), if_pos (Or.inr le_rfl)]
      rw [ef]
      constructor <;> nlinarith
  rcases eq_or_lt_of_le ub with hb1 | hb1
  · -- b = 1
    subst hb1
    have es : s 1 = -2 := by unfold s; norm_num
    rw [es]
    rcases eq_or_lt_of_le la with ha0 | ha0
    · subst ha0
      have eg : g α 0 = 0 := by unfold g; norm_num
      have ef : fAlphaBeta α 0 0 1 = 1 / 2 := by unfold fAlphaBeta; norm_num
      rw [eg, ef]; norm_num
    · have ef : fAlphaBeta α 0 a 1 = 1 := by
        unfold fAlphaBeta
        rw [if_neg (by push Not; constructor <;> intro <;> linarith),
          if_neg (by push Not; constructor <;> linarith), if_pos (Or.inr le_rfl)]
      rw [ef]
      constructor <;> nlinarith
  · have es : s b = 0 := by unfold s; rw [if_neg (by linarith), if_neg (by linarith)]
    rw [es, f_inter ⟨la, ua⟩ hb0 hb1]
    constructor <;> nlinarith

/-- `f_{α,0}` is general-minimax for `0 ≤ α ≤ 2`. -/
lemma minimax {α : ℝ} (a0 : 0 ≤ α) (a2 : α ≤ 2) :
    RegGen.{u} (fAlphaBeta α 0) = ((1 / 4 : ℝ) : EReal) := by
  set f := fAlphaBeta α 0 with hf
  have hagg : IsAggFn f := by
    intro a ha b hb
    have hm : (fAlphaBeta α 0 a b) ∈ Set.Icc (0:ℝ) 1 := by
      unfold fAlphaBeta
      split_ifs
      · norm_num
      · norm_num
      · norm_num
      · have h1 : 0 ≤ ((1 - a) / a) ^ α := Real.rpow_nonneg (div_nonneg (by linarith [ha.2])
          (by linarith [ha.1])) _
        simp only [Real.rpow_zero, mul_one]
        constructor
        · positivity
        · rw [div_le_one (by linarith)]; linarith
    exact hm
  have hfm : Measurable (Function.uncurry f) := by
    rw [hf]; unfold fAlphaBeta Function.uncurry
    refine Measurable.ite ?_ measurable_const (Measurable.ite ?_ measurable_const
      (Measurable.ite ?_ measurable_const ?_))
    · exact ((measurableSet_le measurable_fst measurable_const).inter
        (measurableSet_le measurable_const measurable_snd)).union
        ((measurableSet_le measurable_const measurable_fst).inter
        (measurableSet_le measurable_snd measurable_const))
    · exact (measurableSet_le measurable_fst measurable_const).union
        (measurableSet_le measurable_snd measurable_const)
    · exact (measurableSet_le measurable_const measurable_fst).union
        (measurableSet_le measurable_const measurable_snd)
    · fun_prop
  refine le_antisymm (RegGen_multiplier_certificate_two.{u} f (fun x => 1 - 2 * g α x) s 2 (1 / 4)
    hagg hfm ((g_measurable α).const_mul 2 |>.const_sub 1) s_measurable ?_ ?_ ?_) ?_
  · intro x hx
    obtain ⟨g0, g1, -⟩ := g_band a0 a2 hx
    rw [abs_le]; constructor <;> linarith
  · intro x _
    unfold s
    split_ifs <;> norm_num
  · intro a ha b hb
    exact cert a0 a2 ha hb
  · have e : f (1 / 2) (1 / 2) = 1 / 2 := by
      rw [hf, f_inter ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num)]
      have := (g_band a0 a2 (⟨by norm_num, by norm_num⟩ : (1/2:ℝ) ∈ Set.Icc (0:ℝ) 1)).2.2
      norm_num at this
      nlinarith [sq_nonneg (g α (1 / 2) - 1 / 2)]
    have hd := (RegGen_ge_diag.{u} f (1 / 2) ⟨by norm_num, by norm_num⟩).2
    refine le_trans (EReal.coe_le_coe_iff.2 ?_) hd
    rw [e]; norm_num

lemma swap_eq (α β x₁ x₂ : ℝ) : fAlphaBeta α β x₁ x₂ = fAlphaBeta β α x₂ x₁ := by
  unfold fAlphaBeta
  split_ifs <;> first | rfl | (exfalso; tauto) | ring1

end FABs

/-- **Swapping the experts.** The general worst-case regret of weighted log-odds pooling is
symmetric in the two weights: `R_Gen(f_{α,β}) = R_Gen(f_{β,α})`. -/
theorem RegGen_fAlphaBeta_swap_aux (α β : ℝ) :
    RegGen.{u} (fAlphaBeta α β) = RegGen.{u} (fAlphaBeta β α) := by
  have h := (Reg_relabel_eq.{u} (fAlphaBeta β α) (fun _ => True) (fun _ _ => trivial)
    (fun _ _ => trivial)).1
  have e : (fun x₁ x₂ => fAlphaBeta β α x₂ x₁) = fAlphaBeta α β := by
    funext x₁ x₂; exact (FABs.swap_eq α β x₁ x₂).symm
  rw [e] at h
  exact h

/-- **Log-odds pooling that follows one expert.** For `α ≥ 0`, the weighted log-odds aggregator
`f_{α,0}` (all weight on the first expert) is general-minimax iff `α ≤ 2`; likewise `f_{0,α}`. -/
theorem RegGen_fAlphaBeta_single_iff_aux (α : ℝ) (a0 : 0 ≤ α) :
    (RegGen.{u} (fAlphaBeta α 0) = ((1 / 4 : ℝ) : EReal) ↔ α ≤ 2) ∧
    (RegGen.{u} (fAlphaBeta 0 α) = ((1 / 4 : ℝ) : EReal) ↔ α ≤ 2) := by
  have h1 : RegGen.{u} (fAlphaBeta α 0) = ((1 / 4 : ℝ) : EReal) ↔ α ≤ 2 := by
    constructor
    · intro h
      by_contra hc
      push Not at hc
      have := (RegGen_fAlphaBeta_gt_quarter.{u} α 0 (by linarith)).2
      rw [h] at this
      exact lt_irrefl _ this
    · intro h
      exact FABs.minimax a0 h
  refine ⟨h1, ?_⟩
  rw [RegGen_fAlphaBeta_swap_aux.{u} 0 α]
  exact h1

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (α : ℝ) (a0 : 0 ≤ α) :
    (RegGen.{u} (fAlphaBeta α 0) = ((1 / 4 : ℝ) : EReal) ↔ α ≤ 2) ∧
    (RegGen.{u} (fAlphaBeta 0 α) = ((1 / 4 : ℝ) : EReal) ↔ α ≤ 2) :=
  RegGen_fAlphaBeta_single_iff_aux.{u} α a0
