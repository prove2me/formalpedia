-- Prove2me | solution 1 for MultiLayerCake.LongKnives.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-02T22:13:29.773938+00:00
-- url     : https://prove2.me/submissions/d0660d85-7189-43ca-95c5-bfabca91b618

import Mathlib
import Definitions.hex_0f.hex_bf.Def_MultiLayerCake_LongKnives_Model

open MultiLayerCake.LongKnives

theorem solution {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {m : ℕ}
    (𝔓 : Procedure G) (h : Fin m → G) (hh : Function.Injective h) :
    ∀ x ∈ chessboard G, ∀ g j : G, encode 𝔓 h x j = encode 𝔓 h (actCB g x) (g + j) := by
  classical
  intro x hx g j
  obtain ⟨_, hsum, hrook⟩ := hx
  set σ : Finset (V G) := Finset.univ.filter (fun v => x v ≠ 0) with hσ
  have hne : σ.Nonempty := by
    by_contra hc
    rw [Finset.not_nonempty_iff_eq_empty] at hc
    have : ∑ v, x v = 0 := by
      refine Finset.sum_eq_zero fun v _ => ?_
      by_contra hv
      have : v ∈ σ := by simp [hσ, hv]
      simp [hc] at this
    rw [this] at hsum; exact zero_ne_one hsum
  have hR : IsRookSet σ := by
    intro v hv v' hv' hvv'
    simp only [hσ, Finset.mem_filter, Finset.mem_univ, true_and] at hv hv'
    exact hrook v v' hv hv' hvv'
  have hsupp : Finset.univ.filter (fun v => actCB g x v ≠ 0)
      = σ.image (fun v => (v.1, v.2 + g)) := by
    ext v
    rw [Finset.mem_filter, Finset.mem_image]
    simp only [hσ, Finset.mem_filter, Finset.mem_univ, true_and, actCB]
    constructor
    · intro hb; exact ⟨(v.1, v.2 - g), hb, by ext <;> simp⟩
    · rintro ⟨w, hb, rfl⟩; simpa using hb
  have hP := 𝔓.equivariant σ hne hR g
  funext ℓ
  simp only [encode]
  simp only [← hσ]
  rw [hsupp, hP]
  simp only [Finset.sum_filter, actCB, show g + j - h ℓ - g = j - h ℓ by abel]
  congr 1 <;> exact Fintype.sum_equiv (Equiv.addRight g) _ _ (fun c => by simp)
