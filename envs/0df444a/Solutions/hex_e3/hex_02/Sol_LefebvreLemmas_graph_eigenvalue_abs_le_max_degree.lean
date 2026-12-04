-- Prove2me | solution 1 for LefebvreLemmas.graph_eigenvalue_abs_le_max_degree
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:55:56.131463+00:00
-- url     : https://prove2.me/submissions/c9e1ad0b-ee43-4466-9381-9fc4149457a9

import Mathlib

set_option autoImplicit false
theorem solution {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {μ : ℝ} {x : V → ℝ} (hx : x ≠ 0)
    (h : (G.adjMatrix ℝ).mulVec x = μ • x) :
    |μ| ≤ G.maxDegree := by
  classical
  obtain ⟨z, hz⟩ : ∃ z, x z ≠ 0 := by
    by_contra! hn
    exact hx (funext hn)
  letI : Nonempty V := ⟨z⟩
  obtain ⟨v, hv⟩ := Finite.exists_max (fun u => |x u|)
  have hp : 0 < |x v| := lt_of_lt_of_le (abs_pos.mpr hz) (hv z)
  have he : ∑ w ∈ G.neighborFinset v, x w = μ * x v := by simpa using congrFun h v
  have hb : |μ| * |x v| ≤ (G.degree v : ℝ) * |x v| := calc
    _ = |∑ w ∈ G.neighborFinset v, x w| := by rw [he, abs_mul]
    _ ≤ ∑ w ∈ G.neighborFinset v, |x w| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _w ∈ G.neighborFinset v, |x v| := Finset.sum_le_sum (fun w _ => hv w)
    _ = _ := by simp
  exact (le_of_mul_le_mul_right hb hp).trans (by exact_mod_cast G.degree_le_maxDegree v)
