-- Prove2me | solution 1 for AdaptiveRefresh.Main.RAMImplementation.halves_after_refresh_length
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-11T22:22:01.943652+00:00
-- url     : https://prove2.me/submissions/21cea87f-d503-406d-9a6f-70a7333d4f9d

import Definitions.hex_5a.hex_33.Def_AdaptiveRefresh_Main_RAMSampledGraphState

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

lemma list_ext_perm_length {α : Type*} {l₁ l₂ : List α}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (heq : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁.length = l₂.length :=
  ((List.perm_ext_iff_of_nodup h1 h2).mpr heq).length_eq

theorem _root_.solution {b : SampledBases} {G : Graph} {H' H_rem selectedEdges : List ℕ}
    {halves' : ℕ → List ℕ} {w' : ℕ → ℝ} {nm : ℕ → ℕ} {rm : ℕ → ℝ}
    (hinv : SampledGraphInv b G H' halves' w' nm rm) (u : Fin b.n)
    (hperm : H'.Perm (H_rem ++ selectedEdges))
    (hsel_nd : selectedEdges.Nodup)
    (hrem_out : ∀ idx ∈ H_rem,
      let e := G.getD idx ⟨0, 0, 0, 0⟩; e.u ≠ u.val ∧ e.v ≠ u.val)
    (hsel_inc : ∀ idx ∈ selectedEdges, idx < G.length ∧
      let e := G.getD idx ⟨0, 0, 0, 0⟩; e.u = u.val ∨ e.v = u.val) :
    (halves' u.val).length = selectedEdges.length := by
  let f : ℕ → ℕ := fun idx =>
    if (G.getD idx ⟨0, 0, 0, 0⟩).u = u.val then 2 * idx + 1 else 2 * idx + 2
  have hf_inj : Function.Injective f := by
    intro a b hab
    dsimp [f] at hab
    split_ifs at hab <;> omega
  have hnd_map : (selectedEdges.map f).Nodup := hsel_nd.map hf_inj
  have heq : ∀ h, h ∈ halves' u.val ↔ h ∈ selectedEdges.map f := by
    intro h
    rw [hinv.half_spec u.val u.isLt h, List.mem_map]
    constructor
    · rintro ⟨idx, hidx_H, hidx_lt, ⟨rfl, hu⟩ | ⟨rfl, hv⟩⟩
      have hmem := hperm.mem_iff.mp hidx_H
      rcases List.mem_append.mp hmem with hr | hs
      · have hout := hrem_out idx hr
        simp [List.getD_eq_getElem?_getD, hidx_lt] at hout
        exact (hout.1 hu).elim
      · refine ⟨idx, hs, ?_⟩
        simp [f, List.getD_eq_getElem?_getD, hidx_lt, hu]
      · have hmem := hperm.mem_iff.mp hidx_H
        rcases List.mem_append.mp hmem with hr | hs
        · have hout := hrem_out idx hr
          simp [List.getD_eq_getElem?_getD, hidx_lt] at hout
          exact (hout.2 hv).elim
        · refine ⟨idx, hs, ?_⟩
          have hne := (hinv.validG.2 _ (List.getElem_mem hidx_lt)).2.2.1
          have hnu : G[idx].u ≠ u.val := fun he => hne (he.trans hv.symm)
          simp [f, List.getD_eq_getElem?_getD, hidx_lt, hnu]
    · rintro ⟨idx, hs, rfl⟩
      obtain ⟨hlt, hinc⟩ := hsel_inc idx hs
      refine ⟨idx, hperm.mem_iff.mpr (List.mem_append_right _ hs), hlt, ?_⟩
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at hinc ⊢
      dsimp only [f]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      split_ifs with hu
      · exact Or.inl ⟨rfl, hu⟩
      · exact Or.inr ⟨rfl, hinc.resolve_left hu⟩
  simpa using list_ext_perm_length (hinv.half_inv u.val u.isLt).nodup hnd_map heq

end AdaptiveRefresh.Main.RAMImplementation


