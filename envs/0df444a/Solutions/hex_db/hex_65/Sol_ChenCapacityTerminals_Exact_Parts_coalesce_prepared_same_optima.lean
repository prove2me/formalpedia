-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Parts.coalesce_prepared_same_optima
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:02:10.572009+00:00
-- url     : https://prove2.me/submissions/0e866e77-bb77-4f9f-a132-bbcbe482c678

import Theorems.hex_7f.hex_87.Thm_ChenCapacityTerminals_Exact_Parts_coalesce_preserves_rooted_cuts

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

theorem solution (G : Network) (hV : G.Valid) (r : ℕ) (hr : r ∈ G.vertices)
    (hn : 2 ≤ G.vertices.card) (hreach : ∀ v ∈ G.vertices, PositiveReachable G r v) :
    -- after the Section 2 preprocessing the instance is prepared ...
    Prepared (coalesce G r) r ∧
    -- ... and it has exactly the same rooted optima, with the same values
    (∀ S, OptimalRoot (coalesce G r) r S ↔ OptimalRoot G r S) ∧
    (∀ X, r ∉ X → cut (coalesce G r) X = cut G X) := by
  classical
  obtain ⟨hVe, hValid, hstruct, hnodup, hcut⟩ := Parts.coalesce_preserves_rooted_cuts G hV r
  -- positive reachability survives coalescing
  have hpos : ∀ u w, u ∈ G.vertices → w ∈ G.vertices → u ≠ w → w ≠ r → 0 < weight G {u} {w} →
      ∃ e ∈ (coalesce G r).arcs, e.tail = u ∧ e.head = w ∧ 0 < e.capacity := by
    intro u w hu hw huw hwr hpw
    refine ⟨⟨u, w, weight G {u} {w}⟩, ?_, rfl, rfl, hpw⟩
    unfold coalesce
    simp only [List.mem_map, List.mem_filter, mem_toList, decide_eq_true_eq]
    exact ⟨(u, w), ⟨by simpa [Finset.product_eq_sprod] using ⟨hu, hw⟩, huw, hwr, hpw⟩, rfl⟩
  have hreach' : ∀ v, PositiveReachable G r v → PositiveReachable (coalesce G r) r v := by
    intro v hv
    induction hv with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hst ih =>
      rename_i u w _
      obtain ⟨e, he, htl, hhd, hc⟩ := hst
      by_cases huw : u = w
      · exact huw ▸ ih
      by_cases hwr : w = r
      · exact hwr ▸ Relation.ReflTransGen.refl
      have hle : e.capacity ≤ weight G {u} {w} := by
        unfold weight
        apply List.single_le_sum
        · intro x hx
          rw [List.mem_map] at hx
          obtain ⟨e', he', rfl⟩ := hx
          split_ifs
          · exact (hV e' he').2.2
          · exact le_refl 0
        · rw [List.mem_map]
          exact ⟨e, he, by simp [htl, hhd]⟩
      have hu : u ∈ G.vertices := htl ▸ (hV e he).1
      have hw : w ∈ G.vertices := hhd ▸ (hV e he).2.1
      exact ih.tail (hpos u w hu hw huw hwr (lt_of_lt_of_le hc hle))
  refine ⟨⟨hValid, hVe ▸ hr, hVe ▸ hn, hstruct, hnodup, fun v hv => hreach' v (hreach v (hVe ▸ hv))⟩,
    ?_, hcut⟩
  intro S
  have hside : ∀ X, RootSide (coalesce G r) r X ↔ RootSide G r X := by
    intro X
    unfold RootSide
    rw [hVe]
  constructor
  · rintro ⟨hS, hmin⟩
    refine ⟨(hside S).mp hS, fun Y hY => ?_⟩
    have := hmin Y ((hside Y).mpr hY)
    rwa [hcut S hS.2.2, hcut Y hY.2.2] at this
  · rintro ⟨hS, hmin⟩
    refine ⟨(hside S).mpr hS, fun Y hY => ?_⟩
    have hY' := (hside Y).mp hY
    rw [hcut S hS.2.2, hcut Y hY'.2.2]
    exact hmin Y hY'
