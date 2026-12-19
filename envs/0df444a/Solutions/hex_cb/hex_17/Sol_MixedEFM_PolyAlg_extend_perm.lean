-- Prove2me | solution 1 for MixedEFM.PolyAlg.extend_perm
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T04:28:45.5412+00:00
-- url     : https://prove2.me/submissions/05d58aa5-7c45-483f-9166-c490a9d71f6f

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Equiv.Fin.Basic

open Finset

namespace MixedEFM.PolyAlg

theorem extend_perm_aux {N : ℕ} (f : Fin N → Option (Fin N))
    (hinj : ∀ i j k, f i = some k → f j = some k → i = j)
    (A B : Fin N → Prop) [DecidablePred A] [DecidablePred B]
    (hcard : (univ.filter fun i => f i = none ∧ A i).card =
      (univ.filter fun j => (∀ i, f i ≠ some j) ∧ B j).card) :
    ∃ τ : Equiv.Perm (Fin N), (∀ i k, f i = some k → τ i = k) ∧
      ∀ i, f i = none → (A i ↔ B (τ i)) := by
  classical
  -- domain / image counts
  let D := univ.filter fun i => f i ≠ none
  let Im := univ.filter fun j => ∃ i, f i = some j
  have hDI : D.card = Im.card := by
    apply Finset.card_bij (fun i hi => (f i).get (Option.isSome_iff_ne_none.mpr (mem_filter.mp hi).2))
    · intro i hi
      simp only [Im, mem_filter, mem_univ, true_and]
      exact ⟨i, by simp⟩
    · intro i hi j hj e
      exact hinj i j _ (Option.some_get _).symm (by rw [e]; exact (Option.some_get _).symm)
    · intro j hj
      obtain ⟨i, hi⟩ := (mem_filter.mp hj).2
      exact ⟨i, by simp [D, hi], by simp [hi]⟩
  have hFR : (univ.filter fun i => f i = none).card = N - D.card := by
    have := Finset.card_filter_add_card_filter_not (s := univ) (fun i : Fin N => f i = none)
    simp only [card_univ, Fintype.card_fin] at this
    simp only [D, ne_eq]; omega
  have hFC : (univ.filter fun j => ∀ i, f i ≠ some j).card = N - Im.card := by
    have := Finset.card_filter_add_card_filter_not (s := univ)
      (fun j : Fin N => ∀ i, f i ≠ some j)
    simp only [card_univ, Fintype.card_fin] at this
    have e : (univ.filter fun j : Fin N => ¬ ∀ i, f i ≠ some j) = Im := by
      ext j; simp [Im]
    rw [e] at this; omega
  have split1 := Finset.card_filter_add_card_filter_not
    (s := univ.filter fun i => f i = none) A
  have split2 := Finset.card_filter_add_card_filter_not
    (s := univ.filter fun j => ∀ i, f i ≠ some j) B
  rw [Finset.filter_filter] at split1 split2
  rw [Finset.filter_filter] at split1 split2
  let RA := univ.filter fun i => f i = none ∧ A i
  let RN := univ.filter fun i => f i = none ∧ ¬ A i
  let CB := univ.filter fun j => (∀ i, f i ≠ some j) ∧ B j
  let CN := univ.filter fun j => (∀ i, f i ≠ some j) ∧ ¬ B j
  have h2 : RN.card = CN.card := by
    simp only [RN, CN]; omega
  let e1 : RA ≃ CB := Finset.equivOfCardEq hcard
  let e2 : RN ≃ CN := Finset.equivOfCardEq h2
  let g : Fin N → Fin N := fun i =>
    match h : f i with
    | some k => k
    | none => if hA : A i then (e1 ⟨i, by simp [RA, h, hA]⟩).1 else (e2 ⟨i, by simp [RN, h, hA]⟩).1
  have gsome (i k) (h : f i = some k) : g i = k := by
    simp only [g]; split <;> simp_all
  have gnone (i) (h : f i = none) :
      (A i ∧ g i ∈ CB) ∨ (¬ A i ∧ g i ∈ CN) := by
    by_cases hA : A i
    · left; refine ⟨hA, ?_⟩
      have : g i = (e1 ⟨i, by simp [RA, h, hA]⟩).1 := by
        simp only [g]; split
        · simp_all
        · simp [hA]
      rw [this]; exact (e1 _).2
    · right; refine ⟨hA, ?_⟩
      have : g i = (e2 ⟨i, by simp [RN, h, hA]⟩).1 := by
        simp only [g]; split
        · simp_all
        · simp [hA]
      rw [this]; exact (e2 _).2
  have ginj : Function.Injective g := by
    intro i j e
    rcases hi : f i with _ | k <;> rcases hj : f j with _ | l
    · rcases gnone i hi with ⟨ha, hci⟩ | ⟨ha, hci⟩ <;>
        rcases gnone j hj with ⟨hb, hcj⟩ | ⟨hb, hcj⟩
      · have ei : g i = (e1 ⟨i, by simp [RA, hi, ha]⟩).1 := by
          simp only [g]; split
          · simp_all
          · simp [ha]
        have ej : g j = (e1 ⟨j, by simp [RA, hj, hb]⟩).1 := by
          simp only [g]; split
          · simp_all
          · simp [hb]
        rw [ei, ej] at e
        have := e1.injective (Subtype.ext e)
        simpa using this
      · simp only [CB, CN, mem_filter] at hci hcj; rw [e] at hci; exact absurd hci.2.2 hcj.2.2
      · simp only [CB, CN, mem_filter] at hci hcj; rw [e] at hci; exact absurd hcj.2.2 hci.2.2
      · have ei : g i = (e2 ⟨i, by simp [RN, hi, ha]⟩).1 := by
          simp only [g]; split
          · simp_all
          · simp [ha]
        have ej : g j = (e2 ⟨j, by simp [RN, hj, hb]⟩).1 := by
          simp only [g]; split
          · simp_all
          · simp [hb]
        rw [ei, ej] at e
        have := e2.injective (Subtype.ext e)
        simpa using this
    · exfalso
      rw [gsome j l hj] at e
      rcases gnone i hi with ⟨_, hc⟩ | ⟨_, hc⟩ <;>
        · simp only [CB, CN, mem_filter] at hc; rw [e] at hc; exact hc.2.1 j hj
    · exfalso
      rw [gsome i k hi] at e
      rcases gnone j hj with ⟨_, hc⟩ | ⟨_, hc⟩ <;>
        · simp only [CB, CN, mem_filter] at hc; rw [← e] at hc; exact hc.2.1 i hi
    · rw [gsome i k hi, gsome j l hj] at e
      subst e
      exact hinj i j k hi hj
  let τ := Equiv.ofBijective g (Finite.injective_iff_bijective.mp ginj)
  refine ⟨τ, fun i k h => gsome i k h, fun i h => ?_⟩
  change A i ↔ B (g i)
  rcases gnone i h with ⟨ha, hc⟩ | ⟨ha, hc⟩
  · simp only [CB, mem_filter] at hc; exact ⟨fun _ => hc.2.2, fun _ => ha⟩
  · simp only [CN, mem_filter] at hc; exact ⟨fun h => absurd h ha, fun h => absurd h hc.2.2⟩

end MixedEFM.PolyAlg

theorem solution {N : ℕ} (f : Fin N → Option (Fin N))
    (hinj : ∀ i j k, f i = some k → f j = some k → i = j)
    (A B : Fin N → Prop) [DecidablePred A] [DecidablePred B]
    (hcard : (univ.filter fun i => f i = none ∧ A i).card =
      (univ.filter fun j => (∀ i, f i ≠ some j) ∧ B j).card) :
    ∃ τ : Equiv.Perm (Fin N), (∀ i k, f i = some k → τ i = k) ∧
      ∀ i, f i = none → (A i ↔ B (τ i)) :=
  MixedEFM.PolyAlg.extend_perm_aux f hinj A B hcard

