-- Prove2me | solution 1 for DiestelGraphTheory.plane_tree_edge_count
-- status  : ACCEPTED   (prove)
-- author  : @dErrelict
-- created : 2026-12-02T22:40:46.290992+00:00
-- url     : https://prove2.me/submissions/e551b917-88cd-4b03-a774-ad192b125292

import Definitions.hex_63.hex_7f.Def_DiestelGraphTheory_PlaneGraph

open Set DiestelGraphTheory

set_option maxHeartbeats 1000000

private theorem arc_endpoint_order {P : Set (ℝ × ℝ)} {x y a b : ℝ × ℝ}
    (h : IsArcBetween P x y) (h' : IsArcBetween P a b) :
    (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  obtain ⟨_, f, hf, hfP, hf0, hf1⟩ := h
  obtain ⟨_, g, hg, hgP, hg0, hg1⟩ := h'
  let F := hf.toHomeomorph.trans (Homeomorph.setCongr hfP)
  let G := hg.toHomeomorph.trans (Homeomorph.setCongr hgP)
  let e := F.trans G.symm
  have he (t : unitInterval) : g (e t) = f t := by
    have ht : G (e t) = F t := G.apply_symm_apply (F t)
    exact congrArg Subtype.val ht
  rcases e.continuous.strictMono_of_inj_boundedOrder' e.injective with hm | hm
  · have h0 : e 0 = 0 := by
      obtain ⟨z, hz⟩ := e.surjective 0
      have hle : e 0 ≤ e z := hm.monotone (unitInterval.nonneg' (t := z))
      rw [hz] at hle
      exact le_antisymm hle unitInterval.nonneg'
    have h1 : e 1 = 1 := by
      obtain ⟨z, hz⟩ := e.surjective 1
      have hle : e z ≤ e 1 := hm.monotone (unitInterval.le_one' (t := z))
      rw [hz] at hle
      exact le_antisymm unitInterval.le_one' hle
    left
    exact ⟨by simpa only [h0, hf0, hg0] using (he 0).symm,
      by simpa only [h1, hf1, hg1] using (he 1).symm⟩
  · have h0 : e 0 = 1 := by
      obtain ⟨z, hz⟩ := e.surjective 1
      have hle : e z ≤ e 0 := hm.antitone (unitInterval.nonneg' (t := z))
      rw [hz] at hle
      exact le_antisymm unitInterval.le_one' hle
    have h1 : e 1 = 0 := by
      obtain ⟨z, hz⟩ := e.surjective 0
      have hle : e 1 ≤ e z := hm.antitone (unitInterval.le_one' (t := z))
      rw [hz] at hle
      exact le_antisymm hle unitInterval.nonneg'
    right
    exact ⟨by simpa only [h0, hf0, hg1] using (he 0).symm,
      by simpa only [h1, hf1, hg0] using (he 1).symm⟩

private theorem arc_ends_eq {P : Set (ℝ × ℝ)} {x y : ℝ × ℝ}
    (h : IsArcBetween P x y) : arcEnds P = {x, y} := by
  ext z
  change (∃ w, IsArcBetween P z w ∨ IsArcBetween P w z) ↔ z ∈ ({x, y} : Set (ℝ × ℝ))
  simp only [mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨w, hw | hw⟩
    · rcases arc_endpoint_order hw h with hxy | hyx
      exacts [Or.inl hxy.1, Or.inr hyx.1]
    · rcases arc_endpoint_order hw h with hxy | hyx
      exacts [Or.inr hxy.2, Or.inl hyx.2]
  · rintro (rfl | rfl)
    exacts [⟨y, Or.inl h⟩, ⟨x, Or.inr h⟩]

private theorem arc_ne {P : Set (ℝ × ℝ)} {x y : ℝ × ℝ}
    (h : IsArcBetween P x y) : x ≠ y := by
  obtain ⟨_, f, hf, _, hx, hy⟩ := h
  intro hxy
  have h01 : (0 : unitInterval) = 1 := hf.injective (hx.trans (hxy.trans hy.symm))
  have h01' := congrArg (fun z : unitInterval => (z : ℝ)) h01
  norm_num at h01'

private theorem plane_edge_card (G : PlaneGraph) :
    Nat.card G.E = Nat.card G.toSimpleGraph.edgeSet := by
  classical
  have endpoints (e : G.E) : ∃ x y : G.V, IsArcBetween e.val x.val y.val := by
    obtain ⟨x, hx, y, hy, h⟩ := G.edge_isArc e.val e.property
    exact ⟨⟨x, hx⟩, ⟨y, hy⟩, h⟩
  choose x y hxy using endpoints
  let mapEdge (e : G.E) : G.toSimpleGraph.edgeSet :=
    ⟨s(x e, y e), (G.toSimpleGraph.mem_edgeSet).mpr
      ⟨fun h => arc_ne (hxy e) (congrArg Subtype.val h),
        Or.inl ⟨e.val, e.property, hxy e⟩⟩⟩
  have mapSpec (e : G.E) (a b : G.V) (hab : IsArcBetween e.val a.val b.val) :
      (mapEdge e).val = s(a, b) := by
    apply Sym2.eq_iff.mpr
    rcases arc_endpoint_order (hxy e) hab with h | h
    · exact Or.inl ⟨Subtype.ext h.1, Subtype.ext h.2⟩
    · exact Or.inr ⟨Subtype.ext h.1, Subtype.ext h.2⟩
  apply Nat.card_congr (Equiv.ofBijective mapEdge ⟨?_, ?_⟩)
  · intro e e' he
    apply Subtype.ext
    apply G.ends_injective e.val e.property e'.val e'.property
    rw [arc_ends_eq (hxy e), arc_ends_eq (hxy e')]
    have h : s(x e, y e) = s(x e', y e') := congrArg Subtype.val he
    rcases Sym2.eq_iff.mp h with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [hx, hy]
    · rw [hx, hy, Set.pair_comm]
  · rintro ⟨p, hp⟩
    revert hp
    refine Sym2.inductionOn p ?_
    intro a b hp
    have hab := (G.toSimpleGraph.mem_edgeSet).mp hp
    change a ≠ b ∧ ((∃ e ∈ G.E, IsArcBetween e a.val b.val) ∨
      ∃ e ∈ G.E, IsArcBetween e b.val a.val) at hab
    rcases hab.2 with ⟨e, he, h⟩ | ⟨e, he, h⟩
    · exact ⟨⟨e, he⟩, Subtype.ext (mapSpec ⟨e, he⟩ a b h)⟩
    · refine ⟨⟨e, he⟩, Subtype.ext ((mapSpec ⟨e, he⟩ b a h).trans ?_)⟩
      exact Sym2.eq_iff.mpr (Or.inr ⟨rfl, rfl⟩)

theorem solution (G : PlaneGraph) (hT : G.toSimpleGraph.IsTree) :
    Nat.card G.E + 1 = Nat.card G.V := by
  letI : Finite G.V := G.V_finite
  rw [plane_edge_card G]
  exact (SimpleGraph.isTree_iff_connected_and_card.mp hT).2
