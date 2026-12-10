-- Prove2me | solution 1 for GlobalTheory.LastDbl.sum_fin
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T14:28:51.67327+00:00
-- url     : https://prove2.me/submissions/ce32d573-64ce-4fff-811e-c35e9c066c9e

import Mathlib

theorem solution {G M : Type} [AddCommMonoid M] (s : Finset G) (F : G → M) :
    ∑ g ∈ s, F g = ∑ i : Fin s.card, F (s.equivFin.symm i) := by
  rw [← Finset.sum_coe_sort s F]
  exact Fintype.sum_equiv s.equivFin _ _ (fun x => by simp)
