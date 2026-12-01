-- Prove2me | solution 1 for KKP.bridgeGraph_free
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T02:51:52.803157+00:00
-- url     : https://prove2.me/submissions/c6b9b62a-b7dd-4434-996a-3b55a6a446ae

module
public import Mathlib
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Definitions.hex_54.hex_99.Def_KKP_Bridge
public import Theorems.hex_6c.hex_05.Thm_KKP_forbidden_edge_triangle
public import Theorems.hex_0d.hex_e0.Thm_KKP_triangle_same_side

set_option autoImplicit true
@[expose] public section
public section
open KKP
namespace KKP
theorem _root_.solution (s : ℕ) : forbiddenGraph.Free (bridgeGraph s) := by
  classical
  rintro ⟨f⟩
  have hside (i : Fin 5) : (f i).isLeft = (f 0).isLeft := by
    by_cases hi : i = 0
    · subst i; rfl
    have ha : forbiddenGraph.Adj i 0 := by simp [forbiddenGraph, hi]
    obtain ⟨k, hik, h0k⟩ := forbidden_edge_triangle ha
    exact triangle_same_side (f.toHom.map_rel ha) (f.toHom.map_rel hik)
      (f.toHom.map_rel h0k)
  cases hf0 : f 0 with
  | inl p =>
    have hleft (i : Fin 5) : ∃ p : Fin 3 × Fin s, f i = .inl p := by
      cases hfi : f i with
      | inl q => exact ⟨q, rfl⟩
      | inr b => have h := hside i; simp [hf0, hfi] at h
    choose p hp using hleft
    let c : Fin 4 → Fin 3 := fun i => (p (i.castLE (by decide))).1
    have hc : Function.Injective c := by
      intro i j heq
      by_contra hne
      have hne' : i.castLE (show 4 ≤ 5 by decide) ≠ j.castLE (by decide) := by
        intro h; exact hne (Fin.ext (congrArg (fun x : Fin 5 => x.val) h))
      have ha : forbiddenGraph.Adj (i.castLE (by decide)) (j.castLE (by decide)) := by
        simp only [forbiddenGraph]
        exact ⟨hne', by have hi := i.isLt; have hj := j.isLt; simp only [Fin.val_castLE]; omega⟩
      have h := f.toHom.map_rel ha
      change (bridgeGraph s).Adj (f _) (f _) at h
      rw [hp, hp] at h
      exact h heq
    have hcard := Fintype.card_le_of_injective c hc
    norm_num at hcard
  | inr b =>
    have hright (i : Fin 5) : ∃ b : Fin 4, f i = .inr b := by
      cases hfi : f i with
      | inr c => exact ⟨c, rfl⟩
      | inl p => have h := hside i; simp [hf0, hfi] at h
    choose c hc using hright
    have hinj : Function.Injective c := by
      intro i j heq
      apply f.injective
      change f i = f j
      rw [hc, hc, heq]
    have hcard := Fintype.card_le_of_injective c hinj
    norm_num at hcard
end KKP
