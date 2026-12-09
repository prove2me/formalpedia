-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.exact_orientation_input_subregisters
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T16:19:58.608795+00:00
-- url     : https://prove2.me/submissions/faaca211-a0ea-4578-bea6-54e491672217

import Mathlib
import Definitions.hex_79.hex_81.Def_Section5Verified_Section5OrientationLayout

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1000000

open QAlgorithms QuantumLTF.Membership QuantumLTF.Example Section5OrientationLayout

theorem solution (n q a total : ℕ) (place : Fin (width n q a) ↪ Fin total) :
    ∃ (dst : Fin (n*(a+1)) ↪ Fin total)
      (query : Fin 3 → Fin (n*q+1) ↪ Fin total),
      (∀ k j, dst k ∉ Set.range (query j)) ∧
      (∀ j k, j ≠ k → ∀ i, query j i ∉ Set.range (query k)) ∧
      (∀ k, dst k ∈ Set.range place) ∧
      (∀ j k, query j k ∈ Set.range place) ∧
      (∀ d : DataWire n a, (∀ i k, d ≠ .estimate i k) →
        place (code n q a (.inl d)) ∉ Set.range dst) ∧
      (∀ d : DataWire n a, ∀ j, place (code n q a (.inl d)) ∉ Set.range (query j)) ∧
      ∀ z : Qubits total,
        let rw := split n q a (z ∘ place)
        let x : Fin n → Qubits (a+1) := fun i k => z (dst (finProdFinEquiv (i,k.rev)))
        (rw.1 = estimateBits x ↔
          ∀ d : DataWire n a, (∀ i k, d ≠ .estimate i k) → z (place (code n q a (.inl d))) = false) ∧
        rw.2 = (z ∘ query 0,z ∘ query 1,z ∘ query 2) ∧
        ∀ f, estimateVector f x = WithLp.toLp 2 (fun i => fpVal (a+1) f
          (fun k => z (dst (finProdFinEquiv (i,k))))) := by
  let pair := (finProdFinEquiv : Fin n × Fin (a+1) ≃ Fin (n*(a+1)))
  let dst : Fin (n*(a+1)) ↪ Fin total :=
    ⟨fun k => place (code n q a (.inl (.estimate (pair.symm k).1 (pair.symm k).2.rev))),
      by
        intro i j h
        have H := Sum.inl.inj ((code n q a).injective (place.injective h))
        obtain ⟨h₁,h₂⟩ := DataWire.estimate.inj H
        exact pair.symm.injective (Prod.ext h₁ (Fin.rev_injective h₂))⟩
  let query (j : Fin 3) : Fin (n*q+1) ↪ Fin total :=
    ⟨fun k => place (code n q a (.inr (j,k))),fun _ _ h =>
      (Prod.mk.inj (Sum.inr.inj ((code n q a).injective (place.injective h)))).2⟩
  refine ⟨dst,query,?_,?_,?_,?_,?_,?_,?_⟩
  · intro k j h
    obtain ⟨i,H⟩ := h
    exact Sum.inr_ne_inl ((code n q a).injective (place.injective H))
  · intro j k hj i h
    obtain ⟨i',H⟩ := h
    exact hj ((Prod.mk.inj (Sum.inr.inj ((code n q a).injective (place.injective H)))).1.symm)
  · intro k
    exact ⟨_,rfl⟩
  · intro j k
    exact ⟨_,rfl⟩
  · intro d hd
    rintro ⟨i,H⟩
    exact hd _ _ (Sum.inl.inj ((code n q a).injective (place.injective H))).symm
  · intro d j
    rintro ⟨i,H⟩
    exact Sum.inr_ne_inl ((code n q a).injective (place.injective H))
  intro z rw x
  refine ⟨?_,rfl,?_⟩
  · constructor
    · intro he d h
      have H := congrFun he d
      change z (place (code n q a (.inl d))) = estimateBits x d at H
      rw [H]
      cases d <;> try rfl
      exact False.elim (h _ _ rfl)
    · intro H
      funext d
      change z (place (code n q a (.inl d))) = estimateBits x d
      cases d with
      | estimate i k =>
        change z (place (code n q a (.inl (.estimate i k)))) =
          z (place (code n q a (.inl (.estimate (pair.symm (pair (i,k.rev))).1 (pair.symm (pair (i,k.rev))).2.rev))))
        rw [Equiv.symm_apply_apply,Fin.rev_rev]
      | _ => exact H _ (by intros i k h; cases h)
  · intro f
    change WithLp.toLp 2 (fun i => fpVal (a+1) f
      (fun k => z (dst (finProdFinEquiv (i,k.rev.rev))))) = _
    simp only [Fin.rev_rev]
