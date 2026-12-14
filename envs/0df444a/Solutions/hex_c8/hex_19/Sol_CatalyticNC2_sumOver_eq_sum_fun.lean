-- Prove2me | solution 1 for CatalyticNC2.sumOver_eq_sum_fun
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T09:40:16.77209+00:00
-- url     : https://prove2.me/submissions/a94e9672-a35c-4a2f-9ae1-bf784f2a3b44

import Mathlib
import Definitions.hex_a8.hex_85.Def_CatalyticNC2_Tables
open CatalyticNC2

theorem solution {w W : ℕ} (J : Finset (Fin (w + 1))) (s : CutStates w W)
    (F : Table w W) :
    sumOver J s F =
      ∑ τ : (↥J → Fin W), F (fun c => if h : c ∈ J then τ ⟨c, h⟩ else s c) := by
  unfold sumOver
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_nbij' (fun τ c => if h : c ∈ J then τ ⟨c, h⟩ else s c)
    (fun t c => t c.1) ?_ ?_ ?_ ?_ ?_
  · intro τ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro c hc
    exact dif_neg hc
  · intro t _
    exact Finset.mem_univ _
  · intro τ _
    funext c
    exact dif_pos c.2
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    funext c
    show (if h : c ∈ J then t c else s c) = t c
    by_cases hc : c ∈ J
    · rw [dif_pos hc]
    · rw [dif_neg hc]
      exact (ht c hc).symm
  · intro τ _
    rfl
