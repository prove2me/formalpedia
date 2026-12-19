-- Prove2me | solution 1 for ChoresWMMS.lp_solution_fractional
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T21:20:25.794256+00:00
-- url     : https://prove2.me/submissions/c70dc7d3-412f-49d0-b748-a03f0fa21687

import Definitions.hex_2b.hex_5c.Def_ChoresWMMS_LowerBound

open ChoresWMMS Finset

theorem solution {N M : Type} [Fintype N] [DecidableEq N] [Fintype M]
    (I : ChoresWMMS.Instance N M) (hV : I.Valid) (T : N → ℝ) (α : ℝ) (x : N → M → ℝ)
    (hx0 : ∀ i j, 0 ≤ x i j) (hcap : ∀ i, ∑ j, I.v i j * x i j ≤ α * T i)
    (hcov : ∀ j, ∑ i ∈ univ.filter (fun i => I.v i j ≤ T i), x i j = 1) :
    ∃ X : FractionalAllocation N M,
      (∀ i j, X.f i j ≠ 0 → I.v i j ≤ T i) ∧
      (∀ i j, I.v i j ≤ T i → X.f i j = x i j) ∧
      ∀ i, fracCost I X i ≤ α * T i := by
  classical
  let g : N → M → ℝ := fun i j => if I.v i j ≤ T i then x i j else 0
  have hg0 : ∀ i j, 0 ≤ g i j := by
    intro i j; simp only [g]; split_ifs
    · exact hx0 i j
    · exact le_rfl
  have hgsum : ∀ j, ∑ i, g i j = 1 := by
    intro j
    rw [← hcov j, Finset.sum_filter]
  have hg1 : ∀ i j, g i j ≤ 1 := by
    intro i j
    rw [← hgsum j]
    exact Finset.single_le_sum (fun k _ => hg0 k j) (mem_univ i)
  refine ⟨⟨g, hg0, hg1, hgsum⟩, ?_, ?_, ?_⟩
  · intro i j hne
    by_contra h
    exact hne (by simp [g, h])
  · intro i j h
    simp [g, h]
  · intro i
    unfold fracCost
    refine le_trans (Finset.sum_le_sum (fun j _ => ?_)) (hcap i)
    simp only [g]
    split_ifs
    · exact le_rfl
    · rw [mul_zero]; exact mul_nonneg (hV.2 i j) (hx0 i j)
