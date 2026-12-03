-- Prove2me | solution 1 for DiestelGraphTheory.plane_ordered_arcs
-- status  : ACCEPTED   (prove)
-- author  : @dErrelict
-- created : 2026-12-02T23:15:39.85087+00:00
-- url     : https://prove2.me/submissions/aeae7df3-92c8-4120-bb93-4bc00437e2f5

import Definitions.hex_63.hex_7f.Def_DiestelGraphTheory_PlaneGraph
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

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

private theorem arc_reverse {e : Set (ℝ × ℝ)} {x y : ℝ × ℝ}
    (h : IsArcBetween e x y) : IsArcBetween e y x := by
  obtain ⟨hs, f, hf, hr, h0, h1⟩ := h
  refine ⟨hs, f ∘ unitInterval.symm, hf.comp unitInterval.symmHomeomorph.isEmbedding, ?_, ?_, ?_⟩
  · rw [Set.range_comp, unitInterval.symm_bijective.surjective.range_eq, Set.image_univ, hr]
  · simpa only [Function.comp_apply, unitInterval.symm_zero] using h1
  · simpa only [Function.comp_apply, unitInterval.symm_one] using h0

private theorem edge_on_adj (G : PlaneGraph) {x y : G.V} (h : G.toSimpleGraph.Adj x y) :
    ∃ e ∈ G.E, IsArcBetween e x.val y.val := by
  change x ≠ y ∧ ((∃ e ∈ G.E, IsArcBetween e x.val y.val) ∨
    ∃ e ∈ G.E, IsArcBetween e y.val x.val) at h
  rcases h.2 with ⟨e, he, h⟩ | ⟨e, he, h⟩
  · exact ⟨e, he, h⟩
  · exact ⟨e, he, arc_reverse h⟩

theorem solution (G : PlaneGraph) [Fintype G.V] [LinearOrder G.V] :
    WilliamsonShmoys.HasPlanarDrawingOn G.toSimpleGraph := by
  classical
  choose E hE hArc using fun (u v : G.V) h => edge_on_adj G (x := u) (y := v) h
  choose f hf hRange h0 h1 using fun (u v : G.V) h => (hArc u v h).2
  let γ (u v : G.V) (h : G.toSimpleGraph.Adj u v) : Path u.val v.val :=
    { toFun := f u v h, continuous_toFun := (hf u v h).continuous
      source' := h0 u v h, target' := h1 u v h }
  let arc (u v : G.V) (t : ℝ) : ℝ × ℝ :=
    if h : G.toSimpleGraph.Adj u v then (γ u v h).extend t else u.val
  have ha (u v : G.V) (h : G.toSimpleGraph.Adj u v) :
      arc u v = (γ u v h).extend := by
    funext t
    exact dif_pos h
  have on_edge (u v : G.V) (h : G.toSimpleGraph.Adj u v) (t : ℝ) (ht : t ∈ Icc 0 1) :
      arc u v t ∈ E u v h := by
    rw [ha u v h, (γ u v h).extend_apply ht, ← hRange u v h]
    exact ⟨⟨t, ht⟩, rfl⟩
  have interior (u v : G.V) (h : G.toSimpleGraph.Adj u v) (t : ℝ) (ht : t ∈ Icc 0 1)
      (ht0 : t ≠ 0) (ht1 : t ≠ 1) : arc u v t ∈ arcInterior (E u v h) := by
    refine ⟨on_edge u v h t ht, ?_⟩
    rw [arc_ends_eq (hArc u v h), Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [ha u v h, (γ u v h).extend_apply ht]
    intro he
    rcases he with he | he
    · exact ht0 (congrArg (fun x : unitInterval => (x : ℝ))
        ((hf u v h).injective (he.trans (h0 u v h).symm)))
    · exact ht1 (congrArg (fun x : unitInterval => (x : ℝ))
        ((hf u v h).injective (he.trans (h1 u v h).symm)))
  refine ⟨Subtype.val, arc, Subtype.val_injective, ?_, ?_⟩
  · intro u v _ h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [ha u v h]
      exact (γ u v h).continuous_extend.continuousOn
    · intro t ht s hs heq
      rw [ha u v h, (γ u v h).extend_apply ht, (γ u v h).extend_apply hs] at heq
      exact congrArg (fun x : unitInterval => (x : ℝ)) ((hf u v h).injective heq)
    · rw [ha u v h, Path.extend_zero]
    · rw [ha u v h, Path.extend_one]
    · intro t ht w heq
      exact Set.disjoint_left.mp (G.interior_disjoint_vertices _ (hE u v h))
        (interior u v h t ⟨ht.1.le, ht.2.le⟩ ht.1.ne' ht.2.ne) (heq.symm ▸ w.property)
  · intro u v x y huv hxy h₁ h₂ hne t ht s hs heq
    have hDistinct : E u v h₁ ≠ E x y h₂ := by
      intro h
      have hx := hArc x y h₂
      rw [← h] at hx
      rcases arc_endpoint_order (hArc u v h₁) hx with ⟨hux, hvy⟩ | ⟨huy, hvx⟩
      · exact hne (Prod.ext (Subtype.ext hux) (Subtype.ext hvy))
      · have h₃ : u = y := Subtype.ext huy
        have h₄ : v = x := Subtype.ext hvx
        rw [h₃, h₄] at huv
        exact @lt_asymm G.V (‹LinearOrder G.V›.toPreorder) _ _ huv hxy
    constructor
    · by_contra! hh
      exact Set.disjoint_left.mp (G.interior_disjoint_edges _ (hE u v h₁) _
        (hE x y h₂) hDistinct) (interior u v h₁ t ht hh.1 hh.2)
        (heq.symm ▸ on_edge x y h₂ s hs)
    · by_contra! hh
      exact Set.disjoint_left.mp (G.interior_disjoint_edges _ (hE x y h₂) _
        (hE u v h₁) hDistinct.symm) (interior x y h₂ s hs hh.1 hh.2)
        (heq ▸ on_edge u v h₁ t ht)
