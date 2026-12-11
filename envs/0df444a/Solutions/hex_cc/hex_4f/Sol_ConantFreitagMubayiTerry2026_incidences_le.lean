-- Prove2me | solution 1 for ConantFreitagMubayiTerry2026.incidences_le
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T03:08:12.88821+00:00
-- url     : https://prove2.me/submissions/825c31d7-d888-41b4-bef9-5b38def1977b

import Definitions.hex_30.hex_5e.Def_ConantFreitagMubayiTerry2026_Defs
import Mathlib

namespace ConantFreitagMubayiTerry2026

open scoped BigOperators

theorem incidences_le' {P : Type} [Finite P] (L : Set (Set P)) (hL : IsPartialPlane L)
    (h2 : ∀ l ∈ L, ∃ p q, p ≠ q ∧ p ∈ l ∧ q ∈ l) :
    Nat.card (Incidences L) ≤ Nat.card P * (Nat.card P - 1) := by
  classical
  haveI := Fintype.ofFinite P
  -- for every incidence (p, l) choose another point of l
  have hother : ∀ x : Incidences L, ∃ q : P, q ≠ x.1.1 ∧ q ∈ (x.1.2 : Set P) := by
    rintro ⟨⟨p, l⟩, hx⟩
    obtain ⟨a, b, hab, ha, hb⟩ := h2 l.1 l.2
    by_cases hap : a = p
    · exact ⟨b, fun h => hab (hap.trans h.symm), hb⟩
    · exact ⟨a, hap, ha⟩
  choose φ hφ1 hφ2 using hother
  let ψ : Incidences L → {z : P × P // z.1 ≠ z.2} := fun x => ⟨(φ x, x.1.1), hφ1 x⟩
  have hψ : Function.Injective ψ := by
    rintro ⟨⟨p, l⟩, hx⟩ ⟨⟨p', l'⟩, hx'⟩ h
    have h' := congrArg Subtype.val h
    simp only [ψ, Prod.mk.injEq] at h'
    obtain ⟨hq, hp⟩ := h'
    subst hp
    have hll : l = l' := by
      by_contra hne
      have hne' : (l : Set P) ≠ (l' : Set P) := fun h => hne (Subtype.ext h)
      have := hL _ l.2 _ l'.2 hne'
        ⟨hφ2 ⟨⟨p, l⟩, hx⟩, by rw [hq]; exact hφ2 ⟨⟨p, l'⟩, hx'⟩⟩ ⟨hx, hx'⟩
      exact hφ1 ⟨⟨p, l⟩, hx⟩ this
    subst hll
    rfl
  have hcard : Nat.card {z : P × P // z.1 ≠ z.2} = Nat.card P * (Nat.card P - 1) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have : (Finset.univ.filter fun z : P × P => z.1 ≠ z.2) = Finset.univ.offDiag := by
      ext ⟨a, b⟩; simp
    rw [this, Finset.offDiag_card, Finset.card_univ]
    rw [Nat.mul_sub_one]
  haveI : Finite {z : P × P // z.1 ≠ z.2} := inferInstance
  rw [← hcard]
  exact Nat.card_le_card_of_injective ψ hψ

end ConantFreitagMubayiTerry2026

open ConantFreitagMubayiTerry2026
open scoped BigOperators

theorem solution {P : Type} [Finite P] (L : Set (Set P)) (hL : IsPartialPlane L)
    (h2 : ∀ l ∈ L, ∃ p q, p ≠ q ∧ p ∈ l ∧ q ∈ l) :
    Nat.card (Incidences L) ≤ Nat.card P * (Nat.card P - 1) :=
  incidences_le' L hL h2
