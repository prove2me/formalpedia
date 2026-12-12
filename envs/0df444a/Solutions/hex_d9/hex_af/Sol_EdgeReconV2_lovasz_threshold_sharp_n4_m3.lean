-- Prove2me | solution 1 for EdgeReconV2.lovasz_threshold_sharp_n4_m3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:29:03.973334+00:00
-- url     : https://prove2.me/submissions/259beb4f-d0d1-4ac4-aef5-ed180cd6d725

import Definitions.hex_06.hex_59.Def_EdgeReconV2_96PV85
import Theorems.hex_78.hex_f3.Thm_EdgeReconV2_isGraphIso_iff

open EdgeReconV2 EdgeReconV2.Perm

theorem solution :
    4 * graphEdgeCount graphK13 = 4 * (4 - 1) ∧
    EdgeDeckIso graphK13 graphK3Iso ∧
    (∀ π : Perm 4, IsGraphIso graphK13 graphK3Iso π = false) := by
  have heK13 : graphEdgeList graphK13 = [(⟨0, by omega⟩, ⟨1, by omega⟩),
      (⟨0, by omega⟩, ⟨2, by omega⟩), (⟨0, by omega⟩, ⟨3, by omega⟩)] := rfl
  have heK3 : graphEdgeList graphK3Iso = [(⟨0, by omega⟩, ⟨1, by omega⟩),
      (⟨0, by omega⟩, ⟨2, by omega⟩), (⟨1, by omega⟩, ⟨2, by omega⟩)] := rfl
  have hl1 : (graphEdgeList graphK13).length = 3 := by rw [heK13]; rfl
  have hl2 : (graphEdgeList graphK3Iso).length = 3 := by rw [heK3]; rfl
  refine ⟨by unfold graphEdgeCount; rw [hl1], ?_, ?_⟩
  · -- Construct explicit EdgeDeckIso with identity bijection `bij = id` on `Fin 3`!
    have hlen : (graphEdgeList graphK13).length = (graphEdgeList graphK3Iso).length := by omega
    refine ⟨hlen, fun i => ⟨i.val, by have := i.isLt; omega⟩, fun j => ⟨j.val, by have := j.isLt; omega⟩,
      fun i => Fin.ext rfl, fun j => Fin.ext rfl, ?_⟩
    intro i
    have hi : i.val < 3 := by have := i.isLt; omega
    have h0 : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
    rcases h0 with hv | hv | hv
    · refine ⟨Perm.comp (swapPerm4 ⟨0, by omega⟩ ⟨2, by omega⟩) (swapPerm4 ⟨1, by omega⟩ ⟨3, by omega⟩), ?_⟩
      have heG : (graphEdgeList graphK13).get i = (⟨0, by omega⟩, ⟨1, by omega⟩) := by
        simp only [List.get_eq_getElem, heK13, hv]; rfl
      have heH : (graphEdgeList graphK3Iso).get ⟨i.val, by have := i.isLt; omega⟩ = (⟨0, by omega⟩, ⟨1, by omega⟩) := by
        simp only [List.get_eq_getElem, heK3, hv]; rfl
      rw [heG, heH]; rfl
    · refine ⟨Perm.comp (swapPerm4 ⟨0, by omega⟩ ⟨1, by omega⟩) (swapPerm4 ⟨2, by omega⟩ ⟨3, by omega⟩), ?_⟩
      have heG : (graphEdgeList graphK13).get i = (⟨0, by omega⟩, ⟨2, by omega⟩) := by
        simp only [List.get_eq_getElem, heK13, hv]; rfl
      have heH : (graphEdgeList graphK3Iso).get ⟨i.val, by have := i.isLt; omega⟩ = (⟨0, by omega⟩, ⟨2, by omega⟩) := by
        simp only [List.get_eq_getElem, heK3, hv]; rfl
      rw [heG, heH]; rfl
    · refine ⟨Perm.id 4, ?_⟩
      have heG : (graphEdgeList graphK13).get i = (⟨0, by omega⟩, ⟨3, by omega⟩) := by
        simp only [List.get_eq_getElem, heK13, hv]; rfl
      have heH : (graphEdgeList graphK3Iso).get ⟨i.val, by have := i.isLt; omega⟩ = (⟨1, by omega⟩, ⟨2, by omega⟩) := by
        simp only [List.get_eq_getElem, heK3, hv]; rfl
      rw [heG, heH]; rfl
  · -- No permutation π : Perm 4 can map vertex 0 (adjacent to 1, 2, 3 in K_{1,3}) into K_3 ⊔ K_1!
    intro π
    cases h : IsGraphIso graphK13 graphK3Iso π with
    | false => rfl
    | true =>
      have hiso := (isGraphIso_iff graphK13 graphK3Iso π).mp h
      have ha1 : graphK3Iso.adj (π.fwd ⟨0, by omega⟩) (π.fwd ⟨1, by omega⟩) = true := by
        rw [← hiso ⟨0, by omega⟩ ⟨1, by omega⟩]; rfl
      have ha2 : graphK3Iso.adj (π.fwd ⟨0, by omega⟩) (π.fwd ⟨2, by omega⟩) = true := by
        rw [← hiso ⟨0, by omega⟩ ⟨2, by omega⟩]; rfl
      have ha3 : graphK3Iso.adj (π.fwd ⟨0, by omega⟩) (π.fwd ⟨3, by omega⟩) = true := by
        rw [← hiso ⟨0, by omega⟩ ⟨3, by omega⟩]; rfl
      simp only [graphK3Iso, Bool.and_eq_true, decide_eq_true_eq] at ha1 ha2 ha3
      have h0_lt : (π.fwd ⟨0, by omega⟩).val < 3 := ha1.1.2
      have h1_lt : (π.fwd ⟨1, by omega⟩).val < 3 := ha1.2
      have h2_lt : (π.fwd ⟨2, by omega⟩).val < 3 := ha2.2
      have h3_lt : (π.fwd ⟨3, by omega⟩).val < 3 := ha3.2
      let x : Fin 4 := π.inv ⟨3, by omega⟩
      have hx : (π.fwd x).val = 3 := by
        have : π.fwd x = ⟨3, by omega⟩ := π.right_inv ⟨3, by omega⟩
        rw [this]
      have hx_cases : x = ⟨0, by omega⟩ ∨ x = ⟨1, by omega⟩ ∨ x = ⟨2, by omega⟩ ∨ x = ⟨3, by omega⟩ := by
        have := x.isLt
        have : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 := by omega
        rcases this with hv | hv | hv | hv
        · exact Or.inl (Fin.ext hv)
        · exact Or.inr (Or.inl (Fin.ext hv))
        · exact Or.inr (Or.inr (Or.inl (Fin.ext hv)))
        · exact Or.inr (Or.inr (Or.inr (Fin.ext hv)))
      rcases hx_cases with hx0 | hx1 | hx2 | hx3
      · rw [hx0] at hx; omega
      · rw [hx1] at hx; omega
      · rw [hx2] at hx; omega
      · rw [hx3] at hx; omega
