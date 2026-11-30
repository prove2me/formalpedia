-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Parts.unreachable_zero_cut
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:51:36.619216+00:00
-- url     : https://prove2.me/submissions/23232dc4-1920-449d-915f-f8bd8bb2db9e

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic

set_option autoImplicit false

open Finset in
theorem solution {V E : Type} [DecidableEq V] (arcs : Finset E) (tl hd : E → V) (c : E → ℝ)
    (hc : ∀ e ∈ arcs, 0 ≤ c e) (r : V) (Vs : Finset V)
    (hV : ∀ e ∈ arcs, tl e ∈ Vs) :
    -- the set X of vertices of Vs not reachable from r along positive arcs is a rooted sink side
    -- of capacity zero ...
    (∀ X : Finset V, (∀ v, v ∈ X ↔ v ∈ Vs ∧ ¬ Relation.ReflTransGen
        (fun x y => ∃ e ∈ arcs, tl e = x ∧ hd e = y ∧ 0 < c e) r v) →
      r ∉ X ∧ (arcs.sum fun e => if tl e ∉ X ∧ hd e ∈ X then c e else 0) = 0) ∧
    -- ... and a nonempty rooted sink side of capacity zero exists iff some vertex is unreachable
    ((∃ X : Finset V, X ⊆ Vs ∧ X.Nonempty ∧ r ∉ X ∧
        (arcs.sum fun e => if tl e ∉ X ∧ hd e ∈ X then c e else 0) = 0) ↔
      ∃ v ∈ Vs, ¬ Relation.ReflTransGen (fun x y => ∃ e ∈ arcs, tl e = x ∧ hd e = y ∧ 0 < c e) r v) := by
  -- any zero-capacity rooted side contains no reachable vertex
  have hkey : ∀ X : Finset V, r ∉ X →
      (arcs.sum fun e => if tl e ∉ X ∧ hd e ∈ X then c e else 0) = 0 →
      ∀ v, Relation.ReflTransGen (fun x y => ∃ e ∈ arcs, tl e = x ∧ hd e = y ∧ 0 < c e) r v → v ∉ X := by
    intro X hrX h0 v hv
    induction hv with
    | refl => exact hrX
    | @tail x y _ hxy ih =>
      intro hy
      obtain ⟨e, he, htl, hhd, hpos⟩ := hxy
      have hnn : ∀ e' ∈ arcs, 0 ≤ (if tl e' ∉ X ∧ hd e' ∈ X then c e' else 0) := by
        intro e' he'; split_ifs
        · exact hc e' he'
        · exact le_refl 0
      have := single_le_sum hnn he
      rw [if_pos ⟨htl ▸ ih, hhd ▸ hy⟩] at this
      linarith
  have hpart : ∀ X : Finset V, (∀ v, v ∈ X ↔ v ∈ Vs ∧ ¬ Relation.ReflTransGen
        (fun x y => ∃ e ∈ arcs, tl e = x ∧ hd e = y ∧ 0 < c e) r v) →
      r ∉ X ∧ (arcs.sum fun e => if tl e ∉ X ∧ hd e ∈ X then c e else 0) = 0 := by
    intro X hX
    refine ⟨fun h => ((hX r).mp h).2 Relation.ReflTransGen.refl, ?_⟩
    apply sum_eq_zero
    intro e he
    split_ifs with h
    · obtain ⟨h1, h2⟩ := h
      rw [hX] at h1 h2
      have hR : Relation.ReflTransGen
          (fun x y => ∃ e ∈ arcs, tl e = x ∧ hd e = y ∧ 0 < c e) r (tl e) := by
        by_contra hn
        exact h1 ⟨hV e he, hn⟩
      by_contra hne
      have hpos : 0 < c e := lt_of_le_of_ne (hc e he) (Ne.symm hne)
      exact h2.2 (Relation.ReflTransGen.tail hR ⟨e, he, rfl, rfl, hpos⟩)
    · rfl
  refine ⟨hpart, ?_⟩
  constructor
  · rintro ⟨X, hXV, ⟨v, hv⟩, hrX, h0⟩
    exact ⟨v, hXV hv, fun hR => hkey X hrX h0 v hR hv⟩
  · rintro ⟨v, hv, hnR⟩
    classical
    obtain ⟨hr, h0⟩ := hpart (Vs.filter fun v => ¬ Relation.ReflTransGen
        (fun x y => ∃ e ∈ arcs, tl e = x ∧ hd e = y ∧ 0 < c e) r v) (fun w => mem_filter)
    exact ⟨_, filter_subset _ _, ⟨v, mem_filter.mpr ⟨hv, hnR⟩⟩, hr, h0⟩
