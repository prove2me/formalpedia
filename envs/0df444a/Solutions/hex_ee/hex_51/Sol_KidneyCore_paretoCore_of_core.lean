-- Prove2me | solution 1 for KidneyCore.paretoCore_of_core
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:10:53.105911+00:00
-- url     : https://prove2.me/submissions/bbb2088c-c790-48f7-9044-2f497bd86f9c

import Definitions.hex_dc.hex_04.Def_KidneyCore_ParetoOptimal

open KidneyCore

theorem augmentedUtility_le_card {Org V D : Type*} [Finite V] (E : Economy Org V)
    (A : Augmentation (D := D) E) (X : Exchange A.graph) (i : Org) :
    augmentedUtility E A X i ≤ Nat.card V := by
  unfold augmentedUtility
  exact Finite.card_subtype_le _

theorem solution {Org V : Type*} [Fintype Org] [Fintype V]
    (E : Economy Org V) (d : ℕ) (h : HasSupplementedCoreAtMost E d) :
    HasParetoSupplementedCoreAtMost E d := by
  classical
  obtain ⟨k, hk, A, X, hX⟩ := h
  let B := Fintype.card Org * Nat.card V
  let P : ℕ → Prop := fun n => ∃ Y : Exchange A.graph,
    (∀ i, augmentedUtility E A X i ≤ augmentedUtility E A Y i) ∧
      n ≤ ∑ i, augmentedUtility E A Y i
  have hsum : ∀ Y : Exchange A.graph, ∑ i, augmentedUtility E A Y i ≤ B := by
    intro Y
    calc ∑ i, augmentedUtility E A Y i ≤ ∑ _i : Org, Nat.card V :=
          Finset.sum_le_sum fun i _ => augmentedUtility_le_card E A Y i
      _ = B := by simp [B]
  have hP0 : P 0 := ⟨X, fun i => le_rfl, Nat.zero_le _⟩
  obtain ⟨Y, hXY, hY⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le B) hP0
  refine ⟨k, hk, A, Y, ?_, ?_⟩
  · rintro ⟨S, hS, Z, hZ, hlt⟩
    exact hX ⟨S, hS, Z, hZ, fun i hi => lt_of_le_of_lt (hXY i) (hlt i hi)⟩
  · rintro ⟨Z, hYZ, j, hj⟩
    have hlt : ∑ i, augmentedUtility E A Y i < ∑ i, augmentedUtility E A Z i :=
      Finset.sum_lt_sum (fun i _ => hYZ i) ⟨j, Finset.mem_univ _, hj⟩
    have hPZ : P (Nat.findGreatest P B + 1) :=
      ⟨Z, fun i => (hXY i).trans (hYZ i), by omega⟩
    have := Nat.le_findGreatest (show Nat.findGreatest P B + 1 ≤ B from
      (by have := hsum Z; omega)) hPZ
    omega
