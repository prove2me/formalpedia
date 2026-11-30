-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.nearMaximumEpochDenseObservationsV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T10:44:23.745303+00:00
-- url     : https://prove2.me/submissions/0b14ef5c-77a8-418d-8403-62c0d06f9b8c

import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Tactic
open Set Filter
open scoped NNReal Topology
set_option autoImplicit false

/-- The last physical time above a strict level is obtained from dense
observations and the actual right endpoint. Right continuity is sufficient. -/
theorem solution (X : NNReal → Real) (e : NNReal) (a : Real)
    (q : Nat → NNReal) (hq : Dense (range q))
    (hRC : ∀ t, ContinuousWithinAt X (Ici t) t)
    (hne : ∃ u : NNReal, u ≤ e ∧ a < X u) :
    sSup {v : Real | ∃ u : NNReal, (u : Real) = v ∧ u ≤ e ∧ a < X u} =
      max (if a < X e then (e : Real) else 0)
        (⨆ k : Nat, if q k ≤ e ∧ a < X (q k) then (q k : Real) else 0) := by
  let A := {v : Real | ∃ u : NNReal, (u : Real) = v ∧ u ≤ e ∧ a < X u}
  let B := fun k : Nat => if q k ≤ e ∧ a < X (q k) then (q k : Real) else 0
  let E := if a < X e then (e : Real) else 0
  change sSup A = max E (sSup (range B))
  have hA : A.Nonempty := by
    obtain ⟨u, hu, hx⟩ := hne
    exact ⟨u, u, rfl, hu, hx⟩
  have hAb : BddAbove A := ⟨e, by rintro v ⟨u, rfl, hu, _⟩; exact_mod_cast hu⟩
  have hA0 : 0 ≤ sSup A := by
    obtain ⟨v, u, rfl, hu, hx⟩ := hA
    exact (NNReal.coe_nonneg u).trans (le_csSup hAb ⟨u, rfl, hu, hx⟩)
  have hBb : BddAbove (range B) := ⟨e, by
    rintro _ ⟨k, rfl⟩
    dsimp [B]
    split
    · rename_i h
      exact_mod_cast h.1
    · exact NNReal.coe_nonneg e⟩
  have hB (k : Nat) : B k ≤ sSup A := by
    dsimp [B]
    split
    · rename_i h
      exact le_csSup hAb ⟨q k, rfl, h.1, h.2⟩
    · exact hA0
  have hE : E ≤ sSup A := by
    dsimp [E]
    split
    · rename_i h
      exact le_csSup hAb ⟨e, rfl, le_rfl, h⟩
    · exact hA0
  apply le_antisymm _ (max_le hE (csSup_le (range_nonempty B) (by
    rintro _ ⟨k, rfl⟩; exact hB k)))
  apply csSup_le hA
  rintro _ ⟨u, rfl, hu, hx⟩
  rcases lt_or_eq_of_le hu with hue | rfl
  · obtain ⟨delta, hd, hdelta⟩ := Metric.continuousWithinAt_iff.mp (hRC u)
      (X u - a) (sub_pos.mpr hx)
    have hdn : 0 < delta.toNNReal := Real.toNNReal_pos.mpr hd
    have hmin : u < min e (u + delta.toNNReal) :=
      lt_min hue (lt_add_of_pos_right u hdn)
    obtain ⟨v, ⟨k, rfl⟩, huv, hv⟩ := hq.exists_between hmin
    have hve : q k ≤ e := (hv.trans_le (min_le_left _ _)).le
    have hvd : q k < u + delta.toNNReal := hv.trans_le (min_le_right _ _)
    have hdist : dist (q k) u < delta := by
      rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast huv.le))]
      have hh : (q k : Real) < (u : Real) + (delta.toNNReal : Real) := by exact_mod_cast hvd
      rw [Real.coe_toNNReal _ hd.le] at hh
      linarith
    have hvx := hdelta (show q k ∈ Ici u from huv.le) hdist
    have hgood : a < X (q k) := by
      rw [Real.dist_eq, abs_lt] at hvx
      linarith [hvx.1]
    have hk : B k = (q k : Real) := by simp [B, hve, hgood]
    have hh := le_csSup hBb (show B k ∈ range B from ⟨k,rfl⟩)
    rw [hk] at hh
    exact (show (u : Real) ≤ (q k : Real) by exact_mod_cast huv.le).trans
      (hh.trans (le_max_right _ _))
  · have hE' : E = (u : Real) := by simp [E, hx]
    rw [← hE']
    exact le_max_left _ _
