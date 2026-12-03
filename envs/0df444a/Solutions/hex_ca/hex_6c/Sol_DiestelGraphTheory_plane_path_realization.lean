-- Prove2me | solution 1 for DiestelGraphTheory.plane_path_realization
-- status  : ACCEPTED   (prove)
-- author  : @dErrelict
-- created : 2026-12-02T22:58:48.308355+00:00
-- url     : https://prove2.me/submissions/33c4eb22-ea89-4176-a6a6-d109c8eb84db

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

private theorem arc_reverse {e : Set (ℝ × ℝ)} {x y : ℝ × ℝ}
    (h : IsArcBetween e x y) : IsArcBetween e y x := by
  obtain ⟨hs, f, hf, hr, h0, h1⟩ := h
  refine ⟨hs, f ∘ unitInterval.symm, hf.comp unitInterval.symmHomeomorph.isEmbedding, ?_, ?_, ?_⟩
  · rw [Set.range_comp, unitInterval.symm_bijective.surjective.range_eq, Set.image_univ, hr]
  · simpa only [Function.comp_apply, unitInterval.symm_zero] using h1
  · simpa only [Function.comp_apply, unitInterval.symm_one] using h0

private theorem trans_injective {a b c : (ℝ × ℝ)} (p : Path a b) (q : Path b c)
    (hp : Function.Injective p) (hq : Function.Injective q)
    (hmeet : ∀ z ∈ range p, z ∈ range q → z = b) : Function.Injective (p.trans q) := by
  intro x y h
  rw [Path.trans_apply, Path.trans_apply] at h
  apply Subtype.ext
  split_ifs at h with hx hy
  · have hh := congrArg (fun t : unitInterval => (t : ℝ)) (hp h)
    change 2 * (x : ℝ) = 2 * (y : ℝ) at hh
    linarith
  · have hb := hmeet _ ⟨_, rfl⟩ ⟨_, h.symm⟩
    have hh := congrArg (fun t : unitInterval => (t : ℝ)) (hq (h.symm.trans (hb.trans q.source.symm)))
    change 2 * (y : ℝ) - 1 = 0 at hh
    linarith
  · have hb := hmeet _ ⟨_, rfl⟩ ⟨_, h⟩
    have hh := congrArg (fun t : unitInterval => (t : ℝ)) (hq (h.trans (hb.trans q.source.symm)))
    change 2 * (x : ℝ) - 1 = 0 at hh
    linarith
  · have hh := congrArg (fun t : unitInterval => (t : ℝ)) (hq h)
    change 2 * (x : ℝ) - 1 = 2 * (y : ℝ) - 1 at hh
    linarith

private theorem edge_on_adj (G : PlaneGraph) {x y : G.V} (h : G.toSimpleGraph.Adj x y) :
    ∃ e ∈ G.E, IsArcBetween e x.val y.val := by
  change x ≠ y ∧ ((∃ e ∈ G.E, IsArcBetween e x.val y.val) ∨
    ∃ e ∈ G.E, IsArcBetween e y.val x.val) at h
  rcases h.2 with ⟨e, he, h⟩ | ⟨e, he, h⟩
  · exact ⟨e, he, h⟩
  · exact ⟨e, he, arc_reverse h⟩

private theorem edge_vertices (G : PlaneGraph) {e : Set (ℝ × ℝ)}
    (he : e ∈ G.E) {x y z : ℝ × ℝ} (hArc : IsArcBetween e x y)
    (hzV : z ∈ G.V) (hzE : z ∈ e) : z = x ∨ z = y := by
  have hz : z ∈ arcEnds e := by
    by_contra h
    exact Set.disjoint_left.mp (G.interior_disjoint_vertices e he) ⟨hzE, h⟩ hzV
  rw [arc_ends_eq hArc] at hz
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hz

theorem solution (G : PlaneGraph) {x y : G.V}
    (p : G.toSimpleGraph.Walk x y) (hp : p.IsPath) (hne : x ≠ y) :
    ∃ (A : Set (Set (ℝ × ℝ))) (γ : Path x.val y.val), A ⊆ G.E ∧
      Function.Injective γ ∧ Set.range γ = ⋃₀ A ∧
      (∀ z ∈ G.V, z ∈ ⋃₀ A → ∃ v ∈ p.support, v.val = z) := by
  classical
  induction p with
  | nil => exact (hne rfl).elim
  | @cons x y w hxy p ih =>
    obtain ⟨hTail, hxTail⟩ := (SimpleGraph.Walk.cons_isPath_iff hxy p).mp hp
    obtain ⟨e, he, hArc⟩ := edge_on_adj G hxy
    obtain ⟨f, hf, hfRange, hf0, hf1⟩ := hArc.2
    let q : Path x.val y.val :=
      { toFun := f, continuous_toFun := hf.continuous, source' := hf0, target' := hf1 }
    have hqRange : Set.range q = e := hfRange
    by_cases hyw : y = w
    · subst w
      refine ⟨{e}, q, Set.singleton_subset_iff.mpr he, hf.injective, ?_, ?_⟩
      · simpa using hqRange
      · intro z hzV hz
        rw [Set.sUnion_singleton] at hz
        rcases edge_vertices G he hArc hzV hz with h | h
        · exact ⟨x, by simp, h.symm⟩
        · exact ⟨y, by simp, h.symm⟩
    · obtain ⟨A, r, hA, hrInj, hrRange, hVerts⟩ := ih hTail hyw
      have hxOff : x.val ∉ ⋃₀ A := by
        intro hx
        obtain ⟨z, hz, hzEq⟩ := hVerts x.val x.property hx
        exact hxTail ((Subtype.ext hzEq : z = x) ▸ hz)
      have heOff : e ∉ A :=
        fun h => hxOff (Set.mem_sUnion.mpr ⟨e, h, hfRange ▸ ⟨0, hf0⟩⟩)
      have hMeet (z : ℝ × ℝ) (hzq : z ∈ Set.range q) (hzr : z ∈ Set.range r) :
          z = y.val := by
        rw [hqRange] at hzq
        rw [hrRange] at hzr
        obtain ⟨g, hg, hzg⟩ := Set.mem_sUnion.mp hzr
        have hzg' : z ∈ arcEnds e := by
          by_contra h
          exact Set.disjoint_left.mp (G.interior_disjoint_edges e he g (hA hg)
            (fun heq => heOff (heq.symm ▸ hg))) ⟨hzq, h⟩ hzg
        rw [arc_ends_eq hArc] at hzg'
        rcases Set.mem_insert_iff.mp hzg' with rfl | h
        · exact (hxOff (Set.mem_sUnion.mpr ⟨g, hg, hzg⟩)).elim
        · exact Set.mem_singleton_iff.mp h
      refine ⟨insert e A, q.trans r, Set.insert_subset he hA,
        trans_injective q r hf.injective hrInj hMeet, ?_, ?_⟩
      · rw [Path.trans_range, hqRange, hrRange, Set.sUnion_insert]
      · intro z hzV hz
        rw [Set.sUnion_insert] at hz
        rcases hz with hz | hz
        · rcases edge_vertices G he hArc hzV hz with h | h
          · exact ⟨x, by simp, h.symm⟩
          · exact ⟨y, by simp, h.symm⟩
        · obtain ⟨v, hv, h⟩ := hVerts z hzV hz
          exact ⟨v, by simp [hv], h⟩
