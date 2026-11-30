-- Prove2me | solution 1 for CountingLinExt33.star_factor_condition
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T09:22:46.553244+00:00
-- url     : https://prove2.me/submissions/b758cdf1-fe15-4df7-afc1-e14b4d0f211e

import Mathlib
import Definitions.hex_1a.hex_5f.Def_FCP_LinearExtensions
import Definitions.hex_a3.hex_b8.Def_CountingLinExt33_Main_Orders
import Definitions.hex_fc.hex_c5.Def_CountingLinExt33_Combinatorics

open CountingLinExt33.Main

theorem solution (n : ℕ) (G : SimpleGraph (Fin n)) (C : Finset (Fin n))
    (f : Fin n → Fin n) (hf : CountingLinExt33.IsStarMap G C f) (S : Finset (Fin n))
    (hS : S ⊆ C) :
    Set.ncard {v : Fin n | v ∈ C \ S ∧ ∀ w ∈ C \ S, ¬ G.Adj v w} ≤ 5 * S.card := by
  classical
  let I := (C \ S).filter (fun v => ∀ w ∈ C \ S, ¬ G.Adj v w)
  have hI : {v : Fin n | v ∈ C \ S ∧ ∀ w ∈ C \ S, ¬ G.Adj v w} = (I : Set (Fin n)) := by
    ext v
    change (v ∈ C \ S ∧ ∀ w ∈ C \ S, ¬ G.Adj v w) ↔ v ∈ I
    exact (Finset.mem_filter (p := fun x => ∀ w ∈ C \ S, ¬ G.Adj x w)).symm
  have hSub : I ⊆ C := fun _ hv =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).1
  have hMap : (I : Set (Fin n)).MapsTo f (S : Set (Fin n)) := by
    intro v hv
    have hvFin : v ∈ I := hv
    obtain ⟨hfC, hAdj, _⟩ := hf.1 v (hSub hvFin)
    by_contra hvS
    exact (Finset.mem_filter.mp hvFin).2 (f v) (Finset.mem_sdiff.mpr ⟨hfC, hvS⟩) hAdj
  rw [hI, Set.ncard_coe_finset]
  calc
    I.card = ∑ u ∈ S, (I.filter (fun v => f v = u)).card :=
      Finset.card_eq_sum_card_fiberwise hMap
    _ ≤ ∑ _u ∈ S, 5 := by
      apply Finset.sum_le_sum
      intro u hu
      calc
        (I.filter (fun v => f v = u)).card ≤ (C.filter (fun v => f v = u)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ hSub)
        _ ≤ 5 := hf.2 u (hS hu)
    _ = 5 * S.card := by simp [Nat.mul_comm]
