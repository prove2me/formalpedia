-- Prove2me | solution 1 for DROOptimal.Prescriptor.bledsoe_claim
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:54:05.350751+00:00
-- url     : https://prove2.me/submissions/12f5cfa0-9ae8-440a-944b-1f6b1f8bbb09

import Mathlib
import Definitions.hex_8e.hex_fa.Def_DROOptimal_Predictor_Setting
import Definitions.hex_14.hex_e3.Def_DROOptimal_Prescriptor_Pairs

open DROOptimal.Prescriptor DROOptimal.Predictor

theorem solution {n d : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))} (xhat : DROOptimal.Predictor.Δ d → ↥X)
    (hxhat : QuasiContinuous xhat) :
    Dense {ℙ' : DROOptimal.Predictor.Δ d | ContinuousAt xhat ℙ'} := by
  let r (k : ℕ) : ℝ := 1 / (k + 1 : ℝ)
  let A (k : ℕ) (p : Δ d) := {q : Δ d | dist (xhat p) (xhat q) ≤ r k}
  let G (k : ℕ) := ⋃ p : Δ d, interior (A k p)
  have hopen (k : ℕ) : IsOpen (G k) := isOpen_iUnion fun _ => isOpen_interior
  have hdense (k : ℕ) : Dense (G k) := by
    apply dense_iff_inter_open.mpr
    rintro U hU ⟨p, hp⟩
    have hr : 0 < r k := by unfold r; positivity
    obtain ⟨V, hV, ⟨q, hq⟩, hVU, hdist⟩ := hxhat p (r k) hr U (hU.mem_nhds hp)
    have hVA : V ⊆ A k p := fun y hy => hdist y hy
    exact ⟨q, hVU hq, Set.mem_iUnion.mpr ⟨p, interior_maximal hVA hV hq⟩⟩
  refine (dense_iInter_of_isOpen hopen hdense).mono ?_
  intro x hx
  apply Metric.continuousAt_iff'.mpr
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨p, hp⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hx k)
  have hxA : x ∈ A k p := interior_subset hp
  refine Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp hp) ?_
  intro y hy
  calc
    dist (xhat y) (xhat x) ≤ dist (xhat p) (xhat y) + dist (xhat p) (xhat x) :=
      dist_triangle_left _ _ _
    _ ≤ r k + r k := add_le_add hy hxA
    _ < ε / 2 + ε / 2 := add_lt_add hk hk
    _ = ε := add_halves ε
