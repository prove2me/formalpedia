-- Prove2me | solution 1 for ChoresWMMS.corollary_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:07:24.24952+00:00
-- url     : https://prove2.me/submissions/6023f0af-c9ab-4fc2-9560-7b36bc6ba8e0

import Definitions.hex_68.hex_23.Def_ChoresWMMS_TwoAgent

set_option linter.unusedSectionVars false

noncomputable section

namespace ChoresWMMS

open Finset

section Generic

variable {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M] [DecidableEq M]

theorem wmms_le_of (I : Instance N M) (i : N) (hw : 0 ≤ I.w i) (A : M → N) :
    WMMS I i ≤ I.w i * unfairness I i A := by
  unfold WMMS
  exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ A)) hw

theorem le_wmms_of (I : Instance N M) (i : N) (hw : 0 ≤ I.w i) (c : ℝ)
    (h : ∀ A : M → N, c ≤ unfairness I i A) : I.w i * c ≤ WMMS I i := by
  unfold WMMS
  exact mul_le_mul_of_nonneg_left (Finset.le_inf' _ _ (fun A _ => h A)) hw

theorem le_unfairness (I : Instance N M) (i : N) (A : M → N) (j : N) :
    I.cost i (bundle A j) / I.w j ≤ unfairness I i A :=
  Finset.le_sup' (fun j => I.cost i (bundle A j) / I.w j) (Finset.mem_univ j)

theorem unfairness_le (I : Instance N M) (i : N) (A : M → N) (c : ℝ)
    (h : ∀ j, I.cost i (bundle A j) / I.w j ≤ c) : unfairness I i A ≤ c :=
  Finset.sup'_le _ _ (fun j _ => h j)

theorem cost_bundle_eq (I : Instance N M) (i : N) (A : M → N) (j : N) :
    I.cost i (bundle A j) = ∑ e, if A e = j then I.v i e else 0 := by
  unfold Instance.cost bundle
  rw [Finset.sum_filter]

end Generic

theorem unfairness_two {M : Type} [Fintype M] [DecidableEq M] (I : Instance (Fin 2) M)
    (i : Fin 2) (A : M → Fin 2) :
    unfairness I i A = max (I.cost i (bundle A 0) / I.w 0) (I.cost i (bundle A 1) / I.w 1) := by
  apply le_antisymm
  · apply unfairness_le
    intro j
    fin_cases j
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (le_unfairness I i A 0) (le_unfairness I i A 1)

theorem fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

/-- The cost table of the hard two-agent instance (scaled so that `w_2 = t`). -/
def hardV (α t : ℝ) : Fin 2 → Fin 3 → ℝ :=
  if α < Real.sqrt 2 + 1 then
    ![![α * t, t / 2, t / 2], ![(α + 1) * t / 2, t, (α - 1) * t / 2]]
  else
    ![![α * t, 0, t], ![α * t / 2, t, α * t / 2]]

def hardI (α t : ℝ) : Instance (Fin 2) (Fin 3) := ⟨![α * t, t], hardV α t⟩

theorem sqrt2_facts : 2 < Real.sqrt 2 + 1 ∧ Real.sqrt 2 + 1 < 3 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  constructor <;> nlinarith

theorem cost3 (I : Instance (Fin 2) (Fin 3)) (i : Fin 2) (A : Fin 3 → Fin 2) (j : Fin 2) :
    I.cost i (bundle A j) = (if A 0 = j then I.v i 0 else 0) + (if A 1 = j then I.v i 1 else 0)
      + (if A 2 = j then I.v i 2 else 0) := by
  rw [cost_bundle_eq, Fin.sum_univ_three]

theorem phi_iff (α : ℝ) (hα : 1 ≤ α) : α < (Real.sqrt 5 + 1) / 2 ↔ α ^ 2 < α + 1 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h50 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  constructor
  · intro h; nlinarith
  · intro h; by_contra h'; push Not at h'; nlinarith

theorem s2_iff (α : ℝ) (hα : 1 ≤ α) : α < Real.sqrt 2 + 1 ↔ α ^ 2 < 2 * α + 1 := by
  have h5 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h50 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  constructor
  · intro h; nlinarith
  · intro h; by_contra h'; push Not at h'; nlinarith

theorem s3_iff (α : ℝ) (hα : 1 ≤ α) : α < Real.sqrt 3 + 1 ↔ α ^ 2 < 2 * α + 2 := by
  have h5 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h50 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  constructor
  · intro h; nlinarith
  · intro h; by_contra h'; push Not at h'; nlinarith

theorem formula_poly (α : ℝ) (hα : 1 ≤ α) : twoAgentFormula α =
    if α ^ 2 < α + 1 then 1 / 2 + α / 2
    else if α ^ 2 < 2 * α + 1 then 1 + 1 / (2 * α)
    else if α ^ 2 < 2 * α + 2 then α / 2
    else 1 + 1 / α := by
  unfold twoAgentFormula
  simp only [phi_iff α hα, s2_iff α hα, s3_iff α hα]

theorem formula_region12 (α : ℝ) (hα : 1 ≤ α) (h : α ^ 2 < 2 * α + 1) :
    twoAgentFormula α ≤ 1 / 2 + α / 2 ∧ twoAgentFormula α * α ≤ α + 1 / 2 := by
  have hα0 : 0 < α := by linarith
  rw [formula_poly α hα]
  split_ifs with c1
  · constructor
    · linarith
    · nlinarith
  · constructor
    · rw [add_comm (1 : ℝ), ← le_sub_iff_add_le]
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    · field_simp; linarith

theorem formula_region34 (α : ℝ) (hα : 1 ≤ α) (h : ¬ α ^ 2 < 2 * α + 1) :
    twoAgentFormula α ≤ α / 2 ∧ twoAgentFormula α * α ≤ α + 1 := by
  have hα0 : 0 < α := by linarith
  push Not at h
  rw [formula_poly α hα]
  split_ifs with c1 c2 c3
  · nlinarith
  · exact absurd c2 (not_lt.mpr h)
  · constructor
    · linarith
    · nlinarith
  · push Not at c3
    constructor
    · rw [add_comm (1 : ℝ), ← le_sub_iff_add_le, div_le_iff₀ hα0]
      nlinarith
    · field_simp; linarith

theorem hard_cost_scale (α t : ℝ) (i : Fin 2) (S : Finset (Fin 3)) :
    (hardI α t).cost i S = t * (hardI α 1).cost i S := by
  unfold Instance.cost hardI hardV
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> fin_cases i <;> fin_cases e <;> simp <;> ring

theorem hv1_eq (α t : ℝ) (hcase : α < Real.sqrt 2 + 1) :
    (hardI α t).v = ![![α * t, t / 2, t / 2], ![(α + 1) * t / 2, t, (α - 1) * t / 2]] := by
  show hardV α t = _
  unfold hardV; rw [if_pos hcase]

theorem hv2_eq (α t : ℝ) (hcase : ¬ α < Real.sqrt 2 + 1) :
    (hardI α t).v = ![![α * t, 0, t], ![α * t / 2, t, α * t / 2]] := by
  show hardV α t = _
  unfold hardV; rw [if_neg hcase]

theorem hard_valid (α t : ℝ) (hα : 1 ≤ α) (ht : 0 < t) : (hardI α t).Valid := by
  have hw0 : (hardI α t).w 0 = α * t := rfl
  have hw1 : (hardI α t).w 1 = t := rfl
  refine ⟨fun i => ?_, fun i e => ?_⟩
  · fin_cases i <;> simp [hw0, hw1] <;> positivity
  · by_cases hcase : α < Real.sqrt 2 + 1
    · rw [hv1_eq α t hcase]; fin_cases i <;> fin_cases e <;> simp <;> nlinarith
    · rw [hv2_eq α t hcase]; fin_cases i <;> fin_cases e <;> simp <;> nlinarith

theorem hard1_W0 (α t : ℝ) (hα : 1 ≤ α) (ht : 0 < t) (hcase : α < Real.sqrt 2 + 1) :
    WMMS (hardI α t) 0 = α * t := by
  have hαt : 0 < α * t := by positivity
  have hw0 : (hardI α t).w 0 = α * t := rfl
  have hw1 : (hardI α t).w 1 = t := rfl
  have hv := hv1_eq α t hcase
  apply le_antisymm
  · have := wmms_le_of (hardI α t) 0 hαt.le ![0, 1, 1]
    refine this.trans (le_of_eq ?_)
    rw [unfairness_two, cost3, cost3, hv, hw0, hw1]
    have e1 : t / 2 + t / 2 = t := by ring
    simp [e1, div_self hαt.ne', div_self ht.ne']
  · have := le_wmms_of (hardI α t) 0 hαt.le 1 (fun A => ?_)
    · simpa [hw0] using this
    rw [unfairness_two, cost3, cost3, hv, hw0, hw1]
    rcases fin2_cases (A 0) with h0 | h0 <;> rcases fin2_cases (A 1) with h1 | h1 <;>
      rcases fin2_cases (A 2) with h2' | h2' <;>
      simp [h0, h1, h2'] <;>
      first
      | (left; rw [le_div_iff₀ hαt]; nlinarith)
      | (right; rw [le_div_iff₀ ht]; nlinarith)

theorem hard1_W1 (α t : ℝ) (hα : 1 ≤ α) (ht : 0 < t) (hcase : α < Real.sqrt 2 + 1) :
    WMMS (hardI α t) 1 = t := by
  have hαt : 0 < α * t := by positivity
  have hw0 : (hardI α t).w 0 = α * t := rfl
  have hw1 : (hardI α t).w 1 = t := rfl
  have hv := hv1_eq α t hcase
  obtain ⟨hs2, hs3⟩ := sqrt2_facts
  apply le_antisymm
  · have := wmms_le_of (hardI α t) 1 ht.le ![0, 1, 0]
    refine this.trans (le_of_eq ?_)
    rw [unfairness_two, cost3, cost3, hv, hw0, hw1]
    have e1 : (α + 1) * t / 2 + (α - 1) * t / 2 = α * t := by ring
    simp [e1, div_self hαt.ne', div_self ht.ne']
  · have := le_wmms_of (hardI α t) 1 ht.le 1 (fun A => ?_)
    · simpa [hw1] using this
    rw [unfairness_two, cost3, cost3, hv, hw0, hw1]
    rcases fin2_cases (A 0) with h0 | h0 <;> rcases fin2_cases (A 1) with h1 | h1 <;>
      rcases fin2_cases (A 2) with h2' | h2' <;>
      simp [h0, h1, h2'] <;>
      first
      | (left; rw [le_div_iff₀ hαt]; nlinarith)
      | (right; rw [le_div_iff₀ ht]; nlinarith)

theorem hard2_W0 (α t : ℝ) (hα : 1 ≤ α) (ht : 0 < t) (hcase : ¬ α < Real.sqrt 2 + 1) :
    WMMS (hardI α t) 0 = α * t := by
  have hαt : 0 < α * t := by positivity
  have hw0 : (hardI α t).w 0 = α * t := rfl
  have hw1 : (hardI α t).w 1 = t := rfl
  have hv := hv2_eq α t hcase
  apply le_antisymm
  · have := wmms_le_of (hardI α t) 0 hαt.le ![0, 0, 1]
    refine this.trans (le_of_eq ?_)
    rw [unfairness_two, cost3, cost3, hv, hw0, hw1]
    simp [div_self hαt.ne', div_self ht.ne']
  · have := le_wmms_of (hardI α t) 0 hαt.le 1 (fun A => ?_)
    · simpa [hw0] using this
    rw [unfairness_two, cost3, cost3, hv, hw0, hw1]
    rcases fin2_cases (A 0) with h0 | h0 <;> rcases fin2_cases (A 1) with h1 | h1 <;>
      rcases fin2_cases (A 2) with h2' | h2' <;>
      simp [h0, h1, h2'] <;>
      first
      | (left; rw [le_div_iff₀ hαt]; nlinarith)
      | (right; rw [le_div_iff₀ ht]; nlinarith)

theorem hard2_W1 (α t : ℝ) (hα : 1 ≤ α) (ht : 0 < t) (hcase : ¬ α < Real.sqrt 2 + 1) :
    WMMS (hardI α t) 1 = t := by
  have hαt : 0 < α * t := by positivity
  have hw0 : (hardI α t).w 0 = α * t := rfl
  have hw1 : (hardI α t).w 1 = t := rfl
  have hv := hv2_eq α t hcase
  obtain ⟨hs2, hs3⟩ := sqrt2_facts
  have hα2 : 2 ≤ α := by push Not at hcase; linarith
  apply le_antisymm
  · have := wmms_le_of (hardI α t) 1 ht.le ![0, 1, 0]
    refine this.trans (le_of_eq ?_)
    rw [unfairness_two, cost3, cost3, hv, hw0, hw1]
    have e1 : α * t / 2 + α * t / 2 = α * t := by ring
    simp [e1, div_self hαt.ne', div_self ht.ne']
  · have := le_wmms_of (hardI α t) 1 ht.le 1 (fun A => ?_)
    · simpa [hw1] using this
    rw [unfairness_two, cost3, cost3, hv, hw0, hw1]
    rcases fin2_cases (A 0) with h0 | h0 <;> rcases fin2_cases (A 1) with h1 | h1 <;>
      rcases fin2_cases (A 2) with h2' | h2' <;>
      simp [h0, h1, h2'] <;>
      first
      | (left; rw [le_div_iff₀ hαt]; nlinarith)
      | (right; rw [le_div_iff₀ ht]; nlinarith)

theorem hard_ratio_reduce (α t : ℝ) (hα : 1 ≤ α) (ht : 0 < t) (A : Fin 3 → Fin 2) :
    max ((hardI α t).cost 0 (bundle A 0) / (α * t)) ((hardI α t).cost 1 (bundle A 1) / t) =
      max ((hardI α 1).cost 0 (bundle A 0) / α) ((hardI α 1).cost 1 (bundle A 1)) := by
  have hα0 : 0 < α := by linarith
  rw [hard_cost_scale α t 0, hard_cost_scale α t 1]
  congr 1
  · field_simp
  · field_simp

theorem hard1_ratio (α : ℝ) (hα : 1 ≤ α) (hcase : α < Real.sqrt 2 + 1) (f : ℝ)
    (F1 : f ≤ 1 / 2 + α / 2) (F2 : f * α ≤ α + 1 / 2) (A : Fin 3 → Fin 2) :
    f ≤ max ((hardI α 1).cost 0 (bundle A 0) / α) ((hardI α 1).cost 1 (bundle A 1)) := by
  have hα0 : 0 < α := by linarith
  have hv1 : (hardI α 1).v = ![![α, 1 / 2, 1 / 2], ![(α + 1) / 2, 1, (α - 1) / 2]] := by
    rw [hv1_eq α 1 hcase]; simp
  rw [cost3, cost3, hv1]
  rcases fin2_cases (A 0) with h0 | h0 <;> rcases fin2_cases (A 1) with h1 | h1 <;>
    rcases fin2_cases (A 2) with h2' | h2' <;>
    simp [h0, h1, h2'] <;>
    first
    | (left; rw [le_div_iff₀ hα0]; linarith)
    | (right; linarith)

theorem hard2_ratio (α : ℝ) (hα : 1 ≤ α) (hcase : ¬ α < Real.sqrt 2 + 1) (f : ℝ)
    (F1 : f ≤ α / 2) (F2 : f * α ≤ α + 1) (A : Fin 3 → Fin 2) :
    f ≤ max ((hardI α 1).cost 0 (bundle A 0) / α) ((hardI α 1).cost 1 (bundle A 1)) := by
  have hα0 : 0 < α := by linarith
  have hv2 : (hardI α 1).v = ![![α, 0, 1], ![α / 2, 1, α / 2]] := by
    rw [hv2_eq α 1 hcase]; simp
  rw [cost3, cost3, hv2]
  rcases fin2_cases (A 0) with h0 | h0 <;> rcases fin2_cases (A 1) with h1 | h1 <;>
    rcases fin2_cases (A 2) with h2' | h2' <;>
    simp [h0, h1, h2'] <;>
    first
    | (left; rw [le_div_iff₀ hα0]; linarith)
    | (right; linarith)

theorem hard_main (α t : ℝ) (hα : 1 ≤ α) (ht : 0 < t) :
    (hardI α t).Valid ∧ WMMS (hardI α t) 0 = α * t ∧ WMMS (hardI α t) 1 = t ∧
    ∀ A : Fin 3 → Fin 2, twoAgentFormula α ≤
      max ((hardI α t).cost 0 (bundle A 0) / (α * t)) ((hardI α t).cost 1 (bundle A 1) / t) := by
  refine ⟨hard_valid α t hα ht, ?_, ?_, fun A => ?_⟩
  · by_cases hcase : α < Real.sqrt 2 + 1
    · exact hard1_W0 α t hα ht hcase
    · exact hard2_W0 α t hα ht hcase
  · by_cases hcase : α < Real.sqrt 2 + 1
    · exact hard1_W1 α t hα ht hcase
    · exact hard2_W1 α t hα ht hcase
  · rw [hard_ratio_reduce α t hα ht A]
    by_cases hcase : α < Real.sqrt 2 + 1
    · obtain ⟨F1, F2⟩ := formula_region12 α hα ((s2_iff α hα).1 hcase)
      exact hard1_ratio α hα hcase _ F1 F2 A
    · obtain ⟨F1, F2⟩ := formula_region34 α hα (fun h => hcase ((s2_iff α hα).2 h))
      exact hard2_ratio α hα hcase _ F1 F2 A


theorem formula_gt_one (α : ℝ) (hα : 1 < α) : 1 < twoAgentFormula α := by
  have hα0 : 0 < α := by linarith
  rw [formula_poly α hα.le]
  split_ifs with c1 c2 c3
  · linarith
  · have : 0 < 1 / (2 * α) := by positivity
    linarith
  · nlinarith
  · have : 0 < 1 / α := by positivity
    linarith

end ChoresWMMS

open ChoresWMMS Finset

theorem solution (w₁ w₂ : ℝ) (hw₂ : 0 < w₂) (hw : w₂ < w₁) :
    ∃ (m : ℕ) (v : Fin 2 → Fin m → ℝ), (∀ i e, 0 ≤ v i e) ∧
      ∀ A : Fin m → Fin 2,
        ¬ IsApproxWMMS (⟨![w₁, w₂], v⟩ : Instance (Fin 2) (Fin m)) 1 A := by
  set α : ℝ := w₁ / w₂ with hα_def
  have hα1 : 1 < α := by rw [hα_def, lt_div_iff₀ hw₂]; linarith
  have hαt : α * w₂ = w₁ := by rw [hα_def]; field_simp
  obtain ⟨hV, hW0, hW1, hR⟩ := hard_main α w₂ hα1.le hw₂
  have hI : (⟨![w₁, w₂], hardV α w₂⟩ : Instance (Fin 2) (Fin 3)) = hardI α w₂ := by
    unfold hardI; rw [hαt]
  refine ⟨3, hardV α w₂, hV.2, fun A hA => ?_⟩
  rw [hI] at hA
  have h0 := hA 0
  have h1 := hA 1
  rw [hW0, one_mul] at h0
  rw [hW1, one_mul] at h1
  have hpos : 0 < α * w₂ := by positivity
  have hmax : max ((hardI α w₂).cost 0 (bundle A 0) / (α * w₂))
      ((hardI α w₂).cost 1 (bundle A 1) / w₂) ≤ 1 := by
    apply max_le
    · rw [div_le_one hpos]; exact h0
    · rw [div_le_one hw₂]; exact h1
  have := hR A
  have := formula_gt_one α hα1
  linarith

