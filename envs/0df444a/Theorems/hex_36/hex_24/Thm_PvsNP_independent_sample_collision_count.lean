-- Prove2me | Theorems.hex_36.hex_24.Thm_PvsNP_independent_sample_collision_count
-- name    : PvsNP.independent_sample_collision_count
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-27T20:15:05.308419+00:00
-- url     : https://prove2.me/theorems/3624a486-b6a9-4b16-b467-a308dc8a7bc3
-- title:
--   The exact count of independent sample tuples lying in an agreement set
-- statement:
--   Let a finite set carry an agreement predicate. Among ordered tuples of k independent uniform samples, the number whose entries all agree is the size of the agreement set to the power k.
-- source:
--   Sampling masks on a Boolean cube to compare two degree-bounded block polynomials.

import Mathlib

theorem PvsNP.independent_sample_collision_count {A : Type*} [Fintype A]
    (agree : A → Prop) [DecidablePred agree] (k : ℕ) :
    Fintype.card {x : Fin k → A // ∀ i, agree (x i)} =
      (Finset.univ.filter agree).card ^ k := by sorry
