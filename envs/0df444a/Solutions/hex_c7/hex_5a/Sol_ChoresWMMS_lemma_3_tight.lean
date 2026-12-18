-- Prove2me | solution 1 for ChoresWMMS.lemma_3_tight
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T09:47:50.688566+00:00
-- url     : https://prove2.me/submissions/0549c67e-ad81-4bd2-b76b-56e7d9e194a7

import Definitions.hex_e0.hex_e9.Def_ChoresWMMS_Lemma3Instances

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


theorem formula_ge_one (α : ℝ) (hα : 1 ≤ α) : 1 ≤ twoAgentFormula α := by
  have hα0 : 0 < α := by linarith
  rw [formula_poly α hα]
  split_ifs with c1 c2 c3
  · linarith
  · have : 0 < 1 / (2 * α) := by positivity
    linarith
  · nlinarith
  · have : 0 < 1 / α := by positivity
    linarith

theorem opt_of (I : Instance (Fin 2) (Fin 3)) (f W0 W1 : ℝ) (hW0 : WMMS I 0 = W0)
    (hW1 : WMMS I 1 = W1) (h0 : 0 < W0) (h1 : 0 < W1) (hf1 : 1 ≤ f) (A0 : Fin 3 → Fin 2)
    (hA0 : I.cost 0 (bundle A0 0) ≤ f * W0 ∧ I.cost 1 (bundle A0 1) ≤ f * W1)
    (hlow : ∀ A : Fin 3 → Fin 2, f ≤ max (I.cost 0 (bundle A 0) / W0) (I.cost 1 (bundle A 1) / W1)) :
    IsOptimalRatio I f := by
  refine ⟨⟨hf1, A0, ?_⟩, ?_⟩
  · intro i
    rcases fin2_cases i with rfl | rfl
    · rw [hW0]; exact hA0.1
    · rw [hW1]; exact hA0.2
  · rintro ρ ⟨-, A, hA⟩
    refine (hlow A).trans (max_le ?_ ?_)
    · rw [div_le_iff₀ h0, ← hW0]; exact hA 0
    · rw [div_le_iff₀ h1, ← hW1]; exact hA 1

section I1
variable (α t : ℝ) (hα : 1 ≤ α) (ht : 0 < t)
include hα ht

theorem I1_valid : (lemma3I1 α t).Valid := by
  refine ⟨fun i => ?_, fun i e => ?_⟩
  · fin_cases i <;> simp [lemma3I1] <;> positivity
  · fin_cases i <;> fin_cases e <;> simp [lemma3I1] <;> nlinarith

theorem I1_W0 : WMMS (lemma3I1 α t) 0 = α * t := by
  have hαt : 0 < α * t := by positivity
  have hw0 : (lemma3I1 α t).w 0 = α * t := rfl
  have hw1 : (lemma3I1 α t).w 1 = t := rfl
  have hv : (lemma3I1 α t).v = ![![α * t, t / 2, t / 2], ![(α + 1) * t / 2, t, (α - 1) * t / 2]] := rfl
  apply le_antisymm
  · have := wmms_le_of (lemma3I1 α t) 0 hαt.le ![0, 1, 1]
    refine this.trans (le_of_eq ?_)
    rw [unfairness_two, cost3, cost3, hv, hw0, hw1]
    have e1 : t / 2 + t / 2 = t := by ring
    simp [e1, div_self hαt.ne', div_self ht.ne']
  · have := le_wmms_of (lemma3I1 α t) 0 hαt.le 1 (fun A => ?_)
    · simpa [hw0] using this
    rw [unfairness_two, cost3, cost3, hv, hw0, hw1]
    rcases fin2_cases (A 0) with h0 | h0 <;> rcases fin2_cases (A 1) with h1 | h1 <;>
      rcases fin2_cases (A 2) with h2' | h2' <;>
      simp [h0, h1, h2'] <;>
      first
      | (left; rw [le_div_iff₀ hαt]; nlinarith)
      | (right; rw [le_div_iff₀ ht]; nlinarith)

theorem I1_W1 (hcase : α ≤ Real.sqrt 2 + 1) : WMMS (lemma3I1 α t) 1 = t := by
  have hαt : 0 < α * t := by positivity
  have hw0 : (lemma3I1 α t).w 0 = α * t := rfl
  have hw1 : (lemma3I1 α t).w 1 = t := rfl
  have hv : (lemma3I1 α t).v = ![![α * t, t / 2, t / 2], ![(α + 1) * t / 2, t, (α - 1) * t / 2]] := rfl
  obtain ⟨hs2, hs3⟩ := sqrt2_facts
  have hα3 : α < 3 := by linarith
  apply le_antisymm
  · have := wmms_le_of (lemma3I1 α t) 1 ht.le ![0, 1, 0]
    refine this.trans (le_of_eq ?_)
    rw [unfairness_two, cost3, cost3, hv, hw0, hw1]
    have e1 : (α + 1) * t / 2 + (α - 1) * t / 2 = α * t := by ring
    simp [e1, div_self hαt.ne', div_self ht.ne']
  · have := le_wmms_of (lemma3I1 α t) 1 ht.le 1 (fun A => ?_)
    · simpa [hw1] using this
    rw [unfairness_two, cost3, cost3, hv, hw0, hw1]
    rcases fin2_cases (A 0) with h0 | h0 <;> rcases fin2_cases (A 1) with h1 | h1 <;>
      rcases fin2_cases (A 2) with h2' | h2' <;>
      simp [h0, h1, h2'] <;>
      first
      | (left; rw [le_div_iff₀ hαt]; nlinarith)
      | (right; rw [le_div_iff₀ ht]; nlinarith)

theorem I1_low (f : ℝ) (F1 : f ≤ 1 / 2 + α / 2) (F2 : f * α ≤ α + 1 / 2) (A : Fin 3 → Fin 2) :
    f ≤ max ((lemma3I1 α t).cost 0 (bundle A 0) / (α * t)) ((lemma3I1 α t).cost 1 (bundle A 1) / t) := by
  have hαt : 0 < α * t := by positivity
  have hv : (lemma3I1 α t).v = ![![α * t, t / 2, t / 2], ![(α + 1) * t / 2, t, (α - 1) * t / 2]] := rfl
  rw [cost3, cost3, hv]
  rcases fin2_cases (A 0) with h0 | h0 <;> rcases fin2_cases (A 1) with h1 | h1 <;>
    rcases fin2_cases (A 2) with h2' | h2' <;>
    simp [h0, h1, h2'] <;>
    first
    | (left; rw [le_div_iff₀ hαt]; nlinarith)
    | (right; rw [le_div_iff₀ ht]; nlinarith)

end I1

section I2
variable (α t : ℝ) (hα : 1 ≤ α) (ht : 0 < t)
include hα ht

theorem I2_valid : (lemma3I2 α t).Valid := by
  refine ⟨fun i => ?_, fun i e => ?_⟩
  · fin_cases i <;> simp [lemma3I2] <;> positivity
  · fin_cases i <;> fin_cases e <;> simp [lemma3I2] <;> nlinarith

theorem I2_W0 : WMMS (lemma3I2 α t) 0 = α * t := by
  have hαt : 0 < α * t := by positivity
  have hw0 : (lemma3I2 α t).w 0 = α * t := rfl
  have hw1 : (lemma3I2 α t).w 1 = t := rfl
  have hv : (lemma3I2 α t).v = ![![α * t, 0, t], ![α * t / 2, t, α * t / 2]] := rfl
  apply le_antisymm
  · have := wmms_le_of (lemma3I2 α t) 0 hαt.le ![0, 0, 1]
    refine this.trans (le_of_eq ?_)
    rw [unfairness_two, cost3, cost3, hv, hw0, hw1]
    simp [div_self hαt.ne', div_self ht.ne']
  · have := le_wmms_of (lemma3I2 α t) 0 hαt.le 1 (fun A => ?_)
    · simpa [hw0] using this
    rw [unfairness_two, cost3, cost3, hv, hw0, hw1]
    rcases fin2_cases (A 0) with h0 | h0 <;> rcases fin2_cases (A 1) with h1 | h1 <;>
      rcases fin2_cases (A 2) with h2' | h2' <;>
      simp [h0, h1, h2'] <;>
      first
      | (left; rw [le_div_iff₀ hαt]; nlinarith)
      | (right; rw [le_div_iff₀ ht]; nlinarith)

theorem I2_W1 (hcase : Real.sqrt 2 + 1 < α) : WMMS (lemma3I2 α t) 1 = t := by
  have hαt : 0 < α * t := by positivity
  have hw0 : (lemma3I2 α t).w 0 = α * t := rfl
  have hw1 : (lemma3I2 α t).w 1 = t := rfl
  have hv : (lemma3I2 α t).v = ![![α * t, 0, t], ![α * t / 2, t, α * t / 2]] := rfl
  obtain ⟨hs2, hs3⟩ := sqrt2_facts
  have hα2 : 2 ≤ α := by linarith
  apply le_antisymm
  · have := wmms_le_of (lemma3I2 α t) 1 ht.le ![0, 1, 0]
    refine this.trans (le_of_eq ?_)
    rw [unfairness_two, cost3, cost3, hv, hw0, hw1]
    have e1 : α * t / 2 + α * t / 2 = α * t := by ring
    simp [e1, div_self hαt.ne', div_self ht.ne']
  · have := le_wmms_of (lemma3I2 α t) 1 ht.le 1 (fun A => ?_)
    · simpa [hw1] using this
    rw [unfairness_two, cost3, cost3, hv, hw0, hw1]
    rcases fin2_cases (A 0) with h0 | h0 <;> rcases fin2_cases (A 1) with h1 | h1 <;>
      rcases fin2_cases (A 2) with h2' | h2' <;>
      simp [h0, h1, h2'] <;>
      first
      | (left; rw [le_div_iff₀ hαt]; nlinarith)
      | (right; rw [le_div_iff₀ ht]; nlinarith)

theorem I2_low (f : ℝ) (F1 : f ≤ α / 2) (F2 : f * α ≤ α + 1) (A : Fin 3 → Fin 2) :
    f ≤ max ((lemma3I2 α t).cost 0 (bundle A 0) / (α * t)) ((lemma3I2 α t).cost 1 (bundle A 1) / t) := by
  have hαt : 0 < α * t := by positivity
  have hv : (lemma3I2 α t).v = ![![α * t, 0, t], ![α * t / 2, t, α * t / 2]] := rfl
  rw [cost3, cost3, hv]
  rcases fin2_cases (A 0) with h0 | h0 <;> rcases fin2_cases (A 1) with h1 | h1 <;>
    rcases fin2_cases (A 2) with h2' | h2' <;>
    simp [h0, h1, h2'] <;>
    first
    | (left; rw [le_div_iff₀ hαt]; nlinarith)
    | (right; rw [le_div_iff₀ ht]; nlinarith)

end I2

end ChoresWMMS

open ChoresWMMS Finset in
theorem solution (α t : ℝ) (hα : 1 ≤ α) (ht : 0 < t) :
    (α ≤ Real.sqrt 2 + 1 →
      WMMS (lemma3I1 α t) 0 = α * t ∧ WMMS (lemma3I1 α t) 1 = t ∧
        IsOptimalRatio (lemma3I1 α t) (twoAgentFormula α)) ∧
    (Real.sqrt 2 + 1 < α →
      WMMS (lemma3I2 α t) 0 = α * t ∧ WMMS (lemma3I2 α t) 1 = t ∧
        IsOptimalRatio (lemma3I2 α t) (twoAgentFormula α)) := by
  have hα0 : 0 < α := by linarith
  have hαt : 0 < α * t := by positivity
  have hf1 := formula_ge_one α hα
  refine ⟨fun hcase => ?_, fun hcase => ?_⟩
  · have hW0 := I1_W0 α t hα ht
    have hW1 := I1_W1 α t hα ht hcase
    have hpoly : α ^ 2 ≤ 2 * α + 1 := by
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    have hF : twoAgentFormula α ≤ 1 / 2 + α / 2 ∧ twoAgentFormula α * α ≤ α + 1 / 2 := by
      rw [formula_poly α hα]
      split_ifs with c1 c2 c3
      · constructor
        · linarith
        · nlinarith
      · constructor
        · rw [add_comm (1 : ℝ), ← le_sub_iff_add_le, div_le_iff₀ (by positivity)]
          nlinarith
        · field_simp; linarith
      · constructor
        · linarith
        · nlinarith
      · exfalso; nlinarith
    have hv : (lemma3I1 α t).v =
        ![![α * t, t / 2, t / 2], ![(α + 1) * t / 2, t, (α - 1) * t / 2]] := rfl
    refine ⟨hW0, hW1, ?_⟩
    by_cases c1 : α ^ 2 < α + 1
    · have hfe : twoAgentFormula α = 1 / 2 + α / 2 := by rw [formula_poly α hα, if_pos c1]
      refine opt_of _ _ _ _ hW0 hW1 hαt ht hf1 ![0, 1, 1] ?_
        (fun A => I1_low α t hα ht _ hF.1 hF.2 A)
      rw [cost3, cost3, hv, hfe]
      simp
      constructor <;> nlinarith
    · have hge : α + 1 / 2 ≤ twoAgentFormula α * α := by
        rw [formula_poly α hα, if_neg c1]
        split_ifs with c2 c3
        · field_simp; linarith
        · nlinarith
        · exfalso; nlinarith
      refine opt_of _ _ _ _ hW0 hW1 hαt ht hf1 ![0, 1, 0] ?_
        (fun A => I1_low α t hα ht _ hF.1 hF.2 A)
      rw [cost3, cost3, hv]
      simp
      constructor <;> nlinarith
  · have hW0 := I2_W0 α t hα ht
    have hW1 := I2_W1 α t hα ht hcase
    have hpoly : ¬ α ^ 2 < 2 * α + 1 := fun h => absurd ((s2_iff α hα).2 h) (not_lt.mpr hcase.le)
    obtain ⟨F1, F2⟩ := formula_region34 α hα hpoly
    have hv : (lemma3I2 α t).v = ![![α * t, 0, t], ![α * t / 2, t, α * t / 2]] := rfl
    have c1 : ¬ α ^ 2 < α + 1 := fun h => hpoly (by linarith)
    refine ⟨hW0, hW1, ?_⟩
    by_cases c3 : α ^ 2 < 2 * α + 2
    · have hfe : twoAgentFormula α = α / 2 := by
        rw [formula_poly α hα, if_neg c1, if_neg hpoly, if_pos c3]
      refine opt_of _ _ _ _ hW0 hW1 hαt ht hf1 ![1, 0, 0] ?_
        (fun A => I2_low α t hα ht _ F1 F2 A)
      rw [cost3, cost3, hv, hfe]
      simp
      have hα2 : 2 ≤ α := by nlinarith
      constructor <;> nlinarith
    · have hfe : twoAgentFormula α = 1 + 1 / α := by
        rw [formula_poly α hα, if_neg c1, if_neg hpoly, if_neg c3]
      refine opt_of _ _ _ _ hW0 hW1 hαt ht hf1 ![0, 1, 0] ?_
        (fun A => I2_low α t hα ht _ F1 F2 A)
      rw [cost3, cost3, hv, hfe]
      simp
      have h1 : (1 + α⁻¹) * (α * t) = α * t + t := by field_simp
      rw [h1]
      constructor
      · linarith
      · nlinarith [show 0 < α⁻¹ by positivity]
