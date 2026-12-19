-- Prove2me | solution 1 for Gabric2026.lem_child_periods
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:37:15.144383+00:00
-- url     : https://prove2.me/submissions/62f2f7ed-3461-4295-8338-285181390b1c

import Definitions.hex_27.hex_8f.Def_Gabric2026_Defs
import Mathlib

open Gabric2026

variable {α : Type*} {u r : List α}

private theorem least_spec (hu : u ≠ []) :
    0 < per u ∧ per u ≤ u.length ∧ List.HasPeriod u (per u) := by
  have h : per u ∈ {p | p ≤ u.length ∧ (HasPeriod u p ∨ p = u.length)} :=
    Nat.sInf_mem ⟨u.length, le_rfl, Or.inr rfl⟩
  obtain ⟨hle, hp | hp⟩ := h
  · exact ⟨hp.1, hle, List.hasPeriod_iff_getElem?.2 fun i hi => hp.2 i (by omega)⟩
  · rw [hp]
    exact ⟨List.length_pos_iff.mpr hu, le_rfl, List.hasPeriod_of_length_le _ _ le_rfl⟩

private theorem least_le {p : ℕ} (hp : 0 < p) (h : List.HasPeriod u p) : per u ≤ p := by
  unfold per
  by_cases hle : p ≤ u.length
  · exact Nat.sInf_le ⟨hle, Or.inl ⟨hp, fun i hi => List.hasPeriod_iff_getElem?.1 h i (by omega)⟩⟩
  · exact le_trans (Nat.sInf_le (m := u.length) ⟨le_rfl, Or.inr rfl⟩) (by omega)

private theorem drop_pal (h : u.reverse = u) (i : ℕ) :
    (u.drop i).reverse = u.drop i ↔ List.HasPeriod u i := by
  rw [List.reverse_drop, h, eq_comm, ← List.length_drop (i := i) (l := u),
    ← List.prefix_iff_eq_take, ← List.prefix_append_right_inj (u.take i), List.take_append_drop]
  rfl

variable [DecidableEq α]

private theorem parent_eq (hu : u ≠ []) (h : u.reverse = u) : lpps u = u.drop (per u) := by
  obtain ⟨hp, hle, hper⟩ := least_spec hu
  let P : ℕ → Bool := fun i => decide ((u.tail.drop i).reverse = u.tail.drop i)
  have no : (List.range (per u - 1)).find? P = none := by
    apply List.find?_eq_none.mpr
    intro i hi hh
    have hi' := List.mem_range.mp hi
    simp only [P, List.drop_tail, decide_eq_true_eq] at hh
    have := least_le (by omega : 0 < i + 1) ((drop_pal h _).mp hh)
    omega
  have yes : P (per u - 1) := by
    simpa only [P, List.drop_tail, Nat.sub_add_cancel hp, decide_eq_true_eq] using
      (drop_pal h _).mpr hper
  have found : (List.range (u.tail.length + 1)).find? P = some (per u - 1) := by
    rw [show u.tail.length + 1 = (per u - 1 + 1) + (u.length - per u) by
      rw [List.length_tail]; omega, List.range_add, List.range_succ, List.find?_append,
      List.find?_append, no, List.find?_cons_of_pos yes]
    rfl
  unfold lpps lps
  rw [List.find?_map]
  change ((List.find? P _).map (fun i => u.tail.drop i)).getD [] = _
  rw [found]
  simp only [Option.map_some, Option.getD_some, List.drop_tail, Nat.sub_add_cancel hp]

private theorem edge (hu : u ≠ []) (h : u.reverse = u) (e : lpps u = r) :
    per u = u.length - r.length ∧ per r ≤ per u ∧ List.HasPeriod r (per u) ∧
    u = u.take (per u) ++ r ∧ r <+: u := by
  obtain ⟨hp, hle, hper⟩ := least_spec hu
  rw [parent_eq hu h] at e
  subst r
  have hr := hper.infix (List.drop_suffix (per u) u).isInfix
  exact ⟨by rw [List.length_drop]; omega, least_le hp hr, hr,
    (List.take_append_drop _ _).symm, hper.drop_prefix _⟩

private theorem short_edge (hu : u ≠ []) (h : u.reverse = u) (hr : r ≠ [])
    (e : lpps u = r) (lt : per u < max (per r) (r.length + 1 - per r)) :
    u = r.take (per r) ++ r := by
  obtain ⟨_, hle, hper, hu', pref⟩ := edge hu h e
  obtain ⟨hp, _, hrper⟩ := least_spec hr
  have huPos := (least_spec hu).1
  have g := hrper.gcd hper (by omega)
  have he := le_antisymm (Nat.gcd_le_left (per u) hp)
    (least_le (Nat.gcd_pos_of_pos_left _ hp) g)
  have dvd := Nat.gcd_eq_left_iff_dvd.mp he
  have heq : u = r.take (per u) ++ r := by
    obtain ⟨t, ht⟩ := pref
    have htake : u.take (per u) = r.take (per u) := by
      exact (congrArg (List.take (per u)) ht.symm).trans (List.take_append_of_le_length (by omega))
    rw [htake] at hu'
    exact hu'
  have hsmall : List.HasPeriod u (per r) := by
    rw [heq]
    exact hrper.take_append _ _ _ dvd (by omega)
  rwa [le_antisymm hle (least_le hp hsmall)]

theorem solution {α : Type*} [DecidableEq α] (w r : List α) (hr : r ∈ palFactors w) :
    (∀ u ∈ palFactors w, lpps u = r → per u = u.length - r.length ∧ per r ≤ per u) ∧
    ((palFactors w).filter (fun u => lpps u = r ∧
        per u < max (per r) (r.length + 1 - per r))).card ≤ 1 := by
  constructor
  · intro u hu e
    obtain ⟨_, hn, hp⟩ := Finset.mem_filter.mp hu
    have a := edge hn hp e
    exact ⟨a.1, a.2.1⟩
  · apply Finset.card_le_one.mpr
    intro u hu v hv
    simp only [palFactors, Finset.mem_filter] at hu hv hr
    exact (short_edge hu.1.2.1 hu.1.2.2 hr.2.1 hu.2.1 hu.2.2).trans
      (short_edge hv.1.2.1 hv.1.2.2 hr.2.1 hv.2.1 hv.2.2).symm
