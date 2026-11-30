-- Prove2me | Theorems.hex_15.hex_88.Thm_PvsNP_exists_tuple_with_injective_observations
-- name    : PvsNP.exists_tuple_with_injective_observations
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-28T10:46:41.204071+00:00
-- url     : https://prove2.me/theorems/1588677c-72d9-4583-95f7-fdbbcd7994d8
-- title:
--   A common tuple detected injectively by finite linear observations
-- statement:
--   Let V be a finite vector space over a finite field K, and let a finite family of linear observations on V have kernels of cardinality at most cap. For a positive length r, if the number of observations times |K|^r times cap is smaller than |V|, there exists an r-tuple in V whose coefficient-to-output map is injective for every observation.
-- source:
--   Finite counting for common donor spaces in two-pass replay.

import Mathlib

set_option autoImplicit false

theorem PvsNP.exists_tuple_with_injective_observations {K V : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype V]
    {Group W : Type} [Fintype Group]
    [Fintype K] [AddCommGroup W] [Module K W]
    (r cap : ℕ) (positive : 0 < r) (observation : Group → V →ₗ[K] W)
    (small : ∀ g, Nat.card {v : V // observation g v = 0} ≤ cap)
    (fit : Fintype.card Group * (Fintype.card K)^r * cap < Fintype.card V) :
    ∃ u : Fin r → V, ∀ g,
      Function.Injective (fun c : Fin r → K => observation g (∑ i, c i • u i)) := by sorry
