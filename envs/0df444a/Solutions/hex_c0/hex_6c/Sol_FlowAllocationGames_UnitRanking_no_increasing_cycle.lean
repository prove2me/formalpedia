-- Prove2me | solution 1 for FlowAllocationGames.UnitRanking.no_increasing_cycle
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:25:02.934859+00:00
-- url     : https://prove2.me/submissions/c9ab0557-b11b-42b8-afbf-0e4c0492d5a3

import Mathlib
import Definitions.hex_3a.hex_bd.Def_FlowAllocationGames_UnitRanking_Game
import Definitions.hex_7d.hex_ce.Def_FlowAllocationGames_UnitRanking_Circ
import Definitions.hex_c6.hex_fa.Def_FlowAllocationGames_UnitRanking_IsMaxCirculation

namespace FlowAllocationGames.UnitRanking.NoIncAux

open Function

/-- A self-map of a finite type sending a nonempty set into itself has a periodic point in it. -/
lemma exists_periodic_in {α : Type} [Finite α] (p : α → α) (S : Set α) (hS : Set.MapsTo p S S)
    (e0 : α) (he0 : e0 ∈ S) : ∃ y ∈ S, y ∈ periodicPts p := by
  obtain ⟨i, j, heq, hne⟩ : ∃ i j, p^[i] e0 = p^[j] e0 ∧ i ≠ j := by
    simpa [Injective] using not_injective_infinite_finite (fun k : ℕ => p^[k] e0)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · refine ⟨p^[i] e0, hS.iterate i he0, mk_mem_periodicPts (n := j - i) (by omega) ?_⟩
    show p^[j - i] (p^[i] e0) = p^[i] e0
    rw [← iterate_add_apply, Nat.sub_add_cancel hlt.le, heq]
  · refine ⟨p^[j] e0, hS.iterate j he0, mk_mem_periodicPts (n := i - j) (by omega) ?_⟩
    show p^[i - j] (p^[j] e0) = p^[j] e0
    rw [← iterate_add_apply, Nat.sub_add_cancel hlt.le, heq]

/-- On `D = S ∩ periodicPts p`, `p` maps `D` into `D` and is injective there. -/
lemma mapsTo_D {α : Type} (p : α → α) (S : Set α) (hS : Set.MapsTo p S S) :
    Set.MapsTo p (S ∩ periodicPts p) (S ∩ periodicPts p) :=
  fun _ hx => ⟨hS hx.1, (bijOn_periodicPts p).mapsTo hx.2⟩

end FlowAllocationGames.UnitRanking.NoIncAux

open FlowAllocationGames.UnitRanking FlowAllocationGames.UnitRanking.NoIncAux Function

theorem solution {n m : ℕ} (Γ : Game n m) (x : Circ n m) (hx : IsMaxCirculation Γ x)
    (f' : Fin m → ℕ) (hf' : ∀ e, f' e ≤ Γ.c e) :
    ¬ ((∃ e, x.flow e < f' e) ∧
      ∀ e, x.flow e < f' e → ∃ e', Γ.head e' = Γ.tail e ∧ x.flow e' < f' e') := by
  classical
  rintro ⟨⟨e0, he0⟩, hpred⟩
  let S : Set (Fin m) := {e | x.flow e < f' e}
  let p : Fin m → Fin m := fun e =>
    if h : x.flow e < f' e then Classical.choose (hpred e h) else e
  have hp : ∀ e ∈ S, Γ.head (p e) = Γ.tail e ∧ p e ∈ S := by
    intro e he
    have he' : x.flow e < f' e := he
    simp only [p, dif_pos he']
    exact Classical.choose_spec (hpred e he')
  have hS : Set.MapsTo p S S := fun e he => (hp e he).2
  obtain ⟨y, hyS, hyP⟩ := exists_periodic_in p S hS e0 he0
  let D : Finset (Fin m) := Finset.univ.filter (fun e => e ∈ S ∧ e ∈ periodicPts p)
  have hDm : ∀ e, e ∈ D ↔ e ∈ S ∩ periodicPts p := by
    intro e; simp [D, Set.mem_inter_iff]
  have hmaps : ∀ e ∈ D, p e ∈ D := fun e he =>
    (hDm _).2 (mapsTo_D p S hS ((hDm e).1 he))
  have hinj : Set.InjOn p (D : Set (Fin m)) := fun a ha b hb hab =>
    (bijOn_periodicPts p).injOn ((hDm a).1 ha).2 ((hDm b).1 hb).2 hab
  have himg : D.image p = D := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz
      exact hmaps w hw
    · rw [Finset.card_image_of_injOn hinj]
  -- the counting identity at every node
  have hcount : ∀ v, (D.filter (fun e => Γ.tail e = v)).card =
      (D.filter (fun e => Γ.head e = v)).card := by
    intro v
    apply Finset.card_nbij p
    · intro e he
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_filter] at he ⊢
      refine ⟨hmaps e he.1, ?_⟩
      rw [(hp e ((hDm e).1 he.1).1).1, he.2]
    · intro a ha b hb hab
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ha hb
      exact hinj ha.1 hb.1 hab
    · intro z hz
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hz
      have : z ∈ D.image p := by rw [himg]; exact hz.1
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 this
      refine ⟨w, ?_, rfl⟩
      simp only [Finset.coe_filter, Set.mem_ofPred_eq]
      refine ⟨hw, ?_⟩
      rw [← (hp w ((hDm w).1 hw).1).1]; exact hz.2
  -- the augmented circulation
  let ind : Fin m → ℕ := fun e => if e ∈ D then 1 else 0
  let x' : Circ n m := ⟨fun e => x.flow e + ind e, x.toS, x.fromS⟩
  have hsum : ∀ (P : Fin m → Prop) [DecidablePred P],
      ∑ e ∈ Finset.univ.filter P, (x.flow e + ind e) =
        ∑ e ∈ Finset.univ.filter P, x.flow e + (D.filter P).card := by
    intro P _
    rw [Finset.sum_add_distrib]
    congr 1
    simp only [ind, Finset.sum_boole, Nat.cast_id]
    congr 1
    ext e; simp [and_comm]
  have hcirc : IsCirculation Γ x' := by
    refine ⟨fun e => ?_, hx.1.2.1, fun v => ?_, hx.1.2.2.2⟩
    · show x.flow e + ind e ≤ Γ.c e
      by_cases he : e ∈ D
      · have : x.flow e < f' e := ((hDm e).1 he).1
        simp only [ind, if_pos he]; have := hf' e; omega
      · simp only [ind, if_neg he]; simpa using hx.1.1 e
    · have h := hx.1.2.2.1 v
      show x.fromS v + inFlow Γ (fun e => x.flow e + ind e) v =
        outFlow Γ (fun e => x.flow e + ind e) v + x.toS v
      unfold inFlow outFlow at *
      rw [hsum, hsum, hcount v]
      omega
  have hval := hx.2 x' hcirc
  have hD : y ∈ D := (hDm y).2 ⟨hyS, hyP⟩
  have : circValue x' = circValue x + D.card := by
    unfold circValue
    show ∑ e, (x.flow e + ind e) + _ + _ = _
    have := hsum (fun _ => True)
    simp only [Finset.filter_true] at this
    rw [this]; ring
  have hpos : 0 < D.card := Finset.card_pos.2 ⟨y, hD⟩
  omega
