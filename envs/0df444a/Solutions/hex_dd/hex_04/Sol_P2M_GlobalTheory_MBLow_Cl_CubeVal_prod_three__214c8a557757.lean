-- Prove2me | solution 1 for P2M_GlobalTheory_MBLow_Cl_CubeVal_prod_three__214c8a557757
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T05:35:18.955716+00:00
-- url     : https://prove2.me/submissions/c37a1405-72b4-4a0a-bd72-c2906892270b

import Mathlib

theorem solution {M : Type} [CommMonoid M] (F : Finset (Fin 3) → M) :
    ∏ s, F s = F ∅ * F {0} * F {1} * F {2} * F {0, 1} * F {0, 2} * F {1, 2} * F {0, 1, 2} := by
  have h : (Finset.univ : Finset (Finset (Fin 3))) =
      {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} := by decide
  rw [h]
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton]
  simp only [mul_assoc]
