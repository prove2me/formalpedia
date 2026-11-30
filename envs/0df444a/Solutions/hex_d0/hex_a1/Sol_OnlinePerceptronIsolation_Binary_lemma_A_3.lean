-- Prove2me | solution 1 for OnlinePerceptronIsolation.Binary.lemma_A_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:19:19.511113+00:00
-- url     : https://prove2.me/submissions/eaa68506-266a-468c-8045-3a95ec8c37ac

import Mathlib
import Definitions.hex_c7.hex_9b.Def_OnlinePerceptronIsolation_Binary_Uniqueness
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open OnlinePerceptronIsolation.Binary

/-- two-sided Gaussian tail `P(|g| > L) ≤ 2 exp(-L²/2)` (Chernoff). -/
theorem P3_gauss_tail (L : ℝ) (hL : 0 ≤ L) :
    (gaussianReal 0 1).real {x : ℝ | L < |x|} ≤ 2 * Real.exp (-L ^ 2 / 2) := by
  have hsub : {x : ℝ | L < |x|} ⊆ {x | L ≤ x} ∪ {x | x ≤ -L} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    rcases le_or_gt 0 x with h | h
    · left; rw [abs_of_nonneg h] at hx; exact le_of_lt hx
    · right; rw [abs_of_neg h] at hx; simp only [Set.mem_ofPred_eq]; linarith
  have h1 : (gaussianReal 0 1).real {x : ℝ | L ≤ x} ≤ Real.exp (-L ^ 2 / 2) := by
    have := measure_ge_le_exp_mul_mgf (μ := gaussianReal 0 1) (X := fun x : ℝ => x) (t := L) L hL
      (integrable_exp_mul_gaussianReal L)
    rw [mgf_fun_id_gaussianReal] at this
    convert this using 1
    rw [← Real.exp_add]; congr 1; push_cast; ring
  have h2 : (gaussianReal 0 1).real {x : ℝ | x ≤ -L} ≤ Real.exp (-L ^ 2 / 2) := by
    have := measure_le_le_exp_mul_mgf (μ := gaussianReal 0 1) (X := fun x : ℝ => x) (t := -L) (-L)
      (by linarith) (integrable_exp_mul_gaussianReal (-L))
    rw [mgf_fun_id_gaussianReal] at this
    convert this using 1
    rw [← Real.exp_add]; congr 1; push_cast; ring
  calc (gaussianReal 0 1).real {x : ℝ | L < |x|}
      ≤ (gaussianReal 0 1).real ({x | L ≤ x} ∪ {x | x ≤ -L}) := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := by linarith

theorem P3_exp_bound (m : ℕ) (hm : 2 ≤ m) :
    (m : ℝ) * (2 * Real.exp (-(3 * Real.sqrt (Real.log m)) ^ 2 / 2)) ≤ 2 / m := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hlog : 0 ≤ Real.log m := Real.log_nonneg (by linarith)
  have hsq : (3 * Real.sqrt (Real.log m)) ^ 2 = 9 * Real.log m := by
    rw [mul_pow, Real.sq_sqrt hlog]; ring
  rw [hsq]
  have hle : Real.exp (-(9 * Real.log m) / 2) ≤ Real.exp (-(2 * Real.log m)) :=
    Real.exp_le_exp.mpr (by linarith)
  have heq : Real.exp (-(2 * Real.log m)) = 1 / (m : ℝ) ^ 2 := by
    rw [Real.exp_neg, show 2 * Real.log m = Real.log m + Real.log m by ring, Real.exp_add,
      Real.exp_log hm0]; ring
  rw [heq] at hle
  have : (m : ℝ) * (2 * (1 / (m : ℝ) ^ 2)) = 2 / m := by field_simp
  calc (m : ℝ) * (2 * Real.exp (-(9 * Real.log m) / 2)) ≤ (m : ℝ) * (2 * (1 / (m : ℝ) ^ 2)) := by
        gcongr
    _ = 2 / m := this

theorem solution (m r : ℕ) (hm : 2 ≤ m) (hr : 2 ≤ r)
    (ϕ : (Fin m → ℝ) → ℝ) (hϕ : Measurable ϕ)
    (hsign : ∀ y, ϕ y = 1 ∨ ϕ y = -1) (θ : Fin m → ℝ) :
    (ABPOnline.gaussMat m r).real (uniquenessEvent ϕ θ) ≤
      (ABPOnline.gaussMat m r).real
        {Y | signingScore Y (fun i => ϕ (fun j => Y (j, i))) ∈
          Set.Ici θ \ Set.Ici (fun j => θ j + 6 * Real.sqrt (Real.log m / r))} +
      2 / m := by
  have : IsProbabilityMeasure (ABPOnline.gaussMat m r) := by
    unfold ABPOnline.gaussMat; infer_instance
  set i0 : Fin r := ⟨0, by omega⟩ with hi0
  set L : ℝ := 3 * Real.sqrt (Real.log m) with hL
  have hL0 : 0 ≤ L := by positivity
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hr' : (0 : ℝ) < r := by linarith
  have hsr : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr'
  have hδ : 6 * Real.sqrt (Real.log m / r) = 2 * L / Real.sqrt r := by
    rw [hL, Real.sqrt_div' _ hr'.le]; ring
  set E : Set (Fin m × Fin r → ℝ) := ⋃ j : Fin m, {Y | L < |Y (j, i0)|} with hE
  -- inclusion
  have hsub : uniquenessEvent ϕ θ ⊆
      {Y | signingScore Y (fun i => ϕ (fun j => Y (j, i))) ∈
          Set.Ici θ \ Set.Ici (fun j => θ j + 6 * Real.sqrt (Real.log m / r))} ∪ E := by
    intro Y hY
    obtain ⟨hz, hθ, huniq⟩ := hY
    by_cases hYE : Y ∈ E
    · exact Or.inr hYE
    left
    have hsmall : ∀ j, |Y (j, i0)| ≤ L := by
      intro j; by_contra hc; push Not at hc
      exact hYE (Set.mem_iUnion.mpr ⟨j, hc⟩)
    set z : Fin r → ℝ := fun i => ϕ (fun j => Y (j, i)) with hzdef
    set z' : Fin r → ℝ := fun i => if i = i0 then -z i else z i with hz'
    have hz's : IsSigning z' := by
      intro i
      by_cases h : i = i0
      · simp only [hz', h, if_true]; rcases hz i0 with h1 | h1 <;> rw [h1] <;> norm_num
      · simp only [hz', h, if_false]; exact hz i
    have hne : z' ≠ z := by
      intro heq
      have := congrFun heq i0
      simp only [hz', if_true] at this
      rcases hz i0 with h1 | h1 <;> rw [h1] at this <;> norm_num at this
    have hnot : ¬ θ ≤ signingScore Y z' := fun h => hne (huniq z' hz's h)
    rw [Pi.le_def] at hnot; push Not at hnot
    obtain ⟨j, hj⟩ := hnot
    refine ⟨hθ, ?_⟩
    intro hge
    have hge' := hge j
    simp only at hge'
    have hsum : (∑ i : Fin r, z' i * Y (j, i)) = (∑ i : Fin r, z i * Y (j, i)) - 2 * z i0 * Y (j, i0) := by
      have : (∑ i : Fin r, (z' i * Y (j, i) - z i * Y (j, i))) = -(2 * z i0 * Y (j, i0)) := by
        rw [Finset.sum_eq_single i0]
        · simp only [hz', if_true]; ring
        · intro i _ hi; simp only [hz', hi, if_false]; ring
        · intro h; exact absurd (Finset.mem_univ i0) h
      rw [Finset.sum_sub_distrib] at this; linarith
    have hscore : signingScore Y z' j = signingScore Y z j - 2 * z i0 * Y (j, i0) / Real.sqrt r := by
      unfold signingScore; rw [hsum]; ring
    have hzb : 2 * z i0 * Y (j, i0) ≤ 2 * L := by
      have h1 : z i0 * Y (j, i0) ≤ |Y (j, i0)| := by
        rcases hz i0 with h1 | h1 <;> rw [h1]
        · simp; exact le_abs_self _
        · simp; exact neg_le_abs _
      linarith [hsmall j]
    have : 2 * z i0 * Y (j, i0) / Real.sqrt r ≤ 2 * L / Real.sqrt r :=
      div_le_div_of_nonneg_right hzb hsr.le
    rw [hδ] at hge'
    linarith
  -- bound on E
  have hEbd : (ABPOnline.gaussMat m r).real E ≤ 2 / m := by
    calc (ABPOnline.gaussMat m r).real E ≤ ∑ j : Fin m, (ABPOnline.gaussMat m r).real {Y | L < |Y (j, i0)|} :=
          measureReal_iUnion_fintype_le _
      _ = ∑ _j : Fin m, (gaussianReal 0 1).real {x : ℝ | L < |x|} := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hmp := measurePreserving_eval (fun _ : Fin m × Fin r => gaussianReal 0 1) (j, i0)
          have hs : MeasurableSet {x : ℝ | L < |x|} :=
            measurableSet_lt measurable_const continuous_abs.measurable
          exact hmp.measureReal_preimage hs.nullMeasurableSet
      _ ≤ ∑ _j : Fin m, 2 * Real.exp (-L ^ 2 / 2) :=
          Finset.sum_le_sum fun j _ => P3_gauss_tail L hL0
      _ = (m : ℝ) * (2 * Real.exp (-L ^ 2 / 2)) := by simp
      _ ≤ 2 / m := P3_exp_bound m hm
  calc (ABPOnline.gaussMat m r).real (uniquenessEvent ϕ θ)
      ≤ (ABPOnline.gaussMat m r).real (_ ∪ E) := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := by linarith
