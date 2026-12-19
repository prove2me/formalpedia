-- Prove2me | solution 1 for AIWorkflow.proposition_1
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:51:33.628141+00:00
-- url     : https://prove2.me/submissions/e435b9eb-7366-4d3f-9527-90876992b96d

import Mathlib
import Definitions.hex_a2.hex_8f.Def_AIWorkflow_Workflow

open AIWorkflow

private theorem weighted (x : StepParameters) (h : ValidStepParameters x) :
    standaloneCost x * stepSuccess x = min (stepManual x * stepSuccess x) (stepVerify x) := by
  rw [standaloneCost, min_mul_of_nonneg _ _ h.2.2.1.le, div_mul_cancel₀ _ h.2.2.1.ne']

private theorem criterion (p : Fin 3 → StepParameters) (h : ∀ i, ValidStepParameters (p i)) :
    LocalAIExecutesMiddle p ↔
      let q := fun i => stepSuccess (p i)
      let w := fun i => min (stepManual (p i) * q i) (stepVerify (p i))
      let M := stepManual (p 1)
      stepVerify (p 1) < M * q 1 ∨
      ((stepVerify (p 2) < M * (q 1 * q 2) + w 2 * q 1 ∨
        stepVerify (p 2) < w 0 * (q 1 * q 2) + M * (q 0 * q 1 * q 2) + w 2 * (q 0 * q 1)) ∨
       stepVerify (p 1) < w 0 * q 1 + M * (q 0 * q 1)) := by
  have a := (h 0).2.2.1
  have b := (h 1).2.2.1
  have c := (h 2).2.2.1
  dsimp only
  simp only [LocalAIExecutesMiddle, min_lt_iff, localV0, localVAI0, localV1, localV2,
    localV3, add_lt_add_iff_left, add_lt_add_iff_right, div_lt_iff₀ b,
    div_lt_iff₀ (mul_pos (mul_pos a b) c), div_lt_iff₀ (mul_pos a b),
    ← weighted _ (h 0), ← weighted _ (h 2)]
  rw [add_assoc (standaloneCost (p 0)), add_lt_add_iff_left, div_lt_iff₀ (mul_pos b c)]
  ring_nf

theorem solution :
    (∀ middle : StepParameters,
      ValidStepParameters middle →
      stepManual middle < stepVerify middle / stepSuccess middle →
      ∃ U : Set NeighborParameters,
        U.Nonempty ∧ IsOpen U ∧
        ∀ n ∈ U, InteriorNeighborParameters n ∧
          LocalAIExecutesMiddle (localParameters n middle)) ∧
    (∀ p p' : Fin 3 → StepParameters,
      (∀ i, ValidStepParameters (p i) ∧ ValidStepParameters (p' i)) →
      (∀ i, stepManual (p' i) = stepManual (p i) ∧
        stepVerify (p' i) = stepVerify (p i) ∧
        stepSuccess (p i) ≤ stepSuccess (p' i)) →
      stepManual (p 1) < stepVerify (p 1) / stepSuccess (p 1) →
      LocalAIExecutesMiddle p → LocalAIExecutesMiddle p') := by
  constructor
  · intro x hx _
    let k := 4 / stepSuccess x
    have q := hx.2.2.1
    have kp : 0 < k := by unfold k; positivity
    let U : Set NeighborParameters := {n |
      k < n 0 0 ∧ k < n 0 1 ∧ 1/2 < n 0 2 ∧ n 0 2 < 1 ∧
      0 < n 1 0 ∧ 0 < n 1 1 ∧ n 1 1 < 1 ∧ 1/2 < n 1 2 ∧ n 1 2 < 1}
    refine ⟨U, ⟨![![k+1,k+1,3/4], ![1,1/2,3/4]], ?_⟩, ?_, ?_⟩
    · change k < k + 1 ∧ k < k + 1 ∧ (1:ℝ)/2 < 3/4 ∧ (3:ℝ)/4 < 1 ∧
        (0:ℝ) < 1 ∧ (0:ℝ) < 1/2 ∧ (1:ℝ)/2 < 1 ∧ (1:ℝ)/2 < 3/4 ∧ (3:ℝ)/4 < 1
      norm_num
    · unfold U
      simp only [Set.ofPred_and]
      repeat' first | apply IsOpen.inter | apply isOpen_lt <;> fun_prop
    intro n hn
    obtain ⟨a,b,c,d,e,f,g,h,i⟩ := hn
    refine ⟨?_, ?_⟩
    · intro j
      fin_cases j
      · exact ⟨kp.trans a, kp.trans b, by change 0 < n 0 2; linarith, d⟩
      · exact ⟨e, f, by change 0 < n 1 2; linarith, i⟩
    apply lt_of_le_of_lt ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    change n 1 1 / (n 0 2 * stepSuccess x * n 1 2) <
      min (n 0 0) (n 0 1 / n 0 2) + stepManual x + min (n 1 0) (n 1 1 / n 1 2)
    have c' : 0 < n 0 2 := by linarith
    have h' : 0 < n 1 2 := by linarith
    have low : k < min (n 0 0) (n 0 1 / n 0 2) := by
      exact lt_min a ((lt_div_iff₀ c').mpr ((mul_lt_of_lt_one_right kp d).trans b))
    have nn := le_min e.le (div_pos f h').le
    have ub : n 1 1 / (n 0 2 * stepSuccess x * n 1 2) < k := by
      unfold k
      rw [div_lt_div_iff₀ (by positivity) q]
      have hh : (1/2 : ℝ) * stepSuccess x * (1/2) < n 0 2 * stepSuccess x * n 1 2 := by
        gcongr
      linarith [mul_lt_mul_of_pos_right g q]
    linarith [hx.1]
  · intro p p' hv hi _ hp
    rw [criterion p (fun i => (hv i).1)] at hp
    rw [criterion p' (fun i => (hv i).2)]
    have hq (i) := (hi i).2.2
    have hq0 (i) := (hv i).1.2.2.1.le
    have hq1 (i) := (hv i).2.2.2.1.le
    have hm (i) := (hv i).1.1
    have ht (i) := (hv i).1.2.1.le
    simp only [fun i => (hi i).1, fun i => (hi i).2.1]
    dsimp only at hp
    rcases hp with ha | ((ha | ha) | ha)
    · exact Or.inl (ha.trans_le (mul_le_mul_of_nonneg_left (hq 1) (hm 1)))
    · refine Or.inr (Or.inl (Or.inl (ha.trans_le ?_)))
      gcongr <;> solve_by_elim [mul_nonneg, le_min, hq, hm, ht, hq0, hq1]
    · refine Or.inr (Or.inl (Or.inr (ha.trans_le ?_)))
      gcongr <;> solve_by_elim [mul_nonneg, le_min, hq, hm, ht, hq0, hq1]
    · refine Or.inr (Or.inr (ha.trans_le ?_))
      gcongr <;> solve_by_elim [mul_nonneg, le_min, hq, hm, ht, hq0, hq1]
