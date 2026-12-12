-- Prove2me | solution 2 for EdgeReconV2.lovasz_threshold_sharp_n4_m3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T04:30:02.988618+00:00
-- url     : https://prove2.me/submissions/4e611690-8c3c-4be5-8752-d69747c2af35

import Definitions.hex_06.hex_59.Def_EdgeReconV2_96PV85

open EdgeReconV2 EdgeReconV2.Perm

def tbl4 (a b c d : Fin 4) (i : Fin 4) : Fin 4 :=
  if i = 0 then a else if i = 1 then b else if i = 2 then c else d

def invPerm4 (a b c d : Fin 4) (h : ∀ i, tbl4 a b c d (tbl4 a b c d i) = i) : Perm 4 :=
  ⟨tbl4 a b c d, tbl4 a b c d, h, h⟩

theorem solution :
    4 * graphEdgeCount graphK13 = 4 * (4 - 1) ∧
    EdgeDeckIso graphK13 graphK3Iso ∧
    (∀ π : Perm 4, IsGraphIso graphK13 graphK3Iso π = false) := by
  refine ⟨by decide, ?_, ?_⟩
  · have hl : (graphEdgeList graphK13).length = (graphEdgeList graphK3Iso).length := by decide
    have h3 : (graphEdgeList graphK13).length = 3 := by decide
    refine ⟨hl, fun i => ⟨i.val, by have := i.isLt; omega⟩, fun j => ⟨j.val, by have := j.isLt; omega⟩,
      fun i => rfl, fun j => rfl, ?_⟩
    intro ⟨i, hi⟩
    rw [h3] at hi
    have c0 : IsGraphIso (delEdge graphK13 0 1) (delEdge graphK3Iso 0 1) (invPerm4 2 3 0 1 (by decide)) = true := by decide
    have c1 : IsGraphIso (delEdge graphK13 0 2) (delEdge graphK3Iso 0 2) (invPerm4 1 0 3 2 (by decide)) = true := by decide
    have c2 : IsGraphIso (delEdge graphK13 0 3) (delEdge graphK3Iso 1 2) (invPerm4 0 1 2 3 (by decide)) = true := by decide
    match i, hi with
    | 0, _ => exact ⟨_, c0⟩
    | 1, _ => exact ⟨_, c1⟩
    | 2, _ => exact ⟨_, c2⟩
    | n+3, h => omega
  · intro π
    have key : ∀ a b c d : Fin 4, ((a != b) && (a != c) && (a != d) && (b != c) && (b != d) && (c != d) &&
        (graphK3Iso.adj a b && graphK3Iso.adj a c && graphK3Iso.adj a d)) = false := by decide
    have hE : graphEdgeList graphK13 = [(0,1),(0,2),(0,3)] := by decide
    have hne : ∀ i j : Fin 4, i ≠ j → (π.fwd i != π.fwd j) = true := by
      intro i j hij
      simp only [bne_iff_ne, ne_eq]
      intro h; exact hij (π.fwd_inj h)
    have h1 := key (π.fwd 0) (π.fwd 1) (π.fwd 2) (π.fwd 3)
    rw [hne 0 1 (by decide), hne 0 2 (by decide), hne 0 3 (by decide), hne 1 2 (by decide),
      hne 1 3 (by decide), hne 2 3 (by decide)] at h1
    have h2 : IsSubgraphEmb graphK13 graphK3Iso π = false := by
      unfold IsSubgraphEmb
      rw [hE]
      simpa [List.all_cons, List.all_nil] using h1
    unfold IsGraphIso
    rw [h2]; rfl
