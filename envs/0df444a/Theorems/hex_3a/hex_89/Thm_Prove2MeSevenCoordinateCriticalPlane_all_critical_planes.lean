-- Prove2me | Theorems.hex_3a.hex_89.Thm_Prove2MeSevenCoordinateCriticalPlane_all_critical_planes
-- name    : Prove2MeSevenCoordinateCriticalPlane.all_critical_planes
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T04:43:02.068963+00:00
-- url     : https://prove2.me/theorems/3a89fcd1-e417-5919-a354-4464c9ecff6b
-- title:
--   Exact rational-plane classification and its converse
-- statement:
--   For every pair of real-linearly independent integer seven-vectors w,z, their plane modulo integers has loneliness 1/7 exactly when it equals the plane (s,2s,3s,4s,5s,6s,t) up to coordinate permutation and signs. [Original source](https://arxiv.org/html/2610.40694v1#S11) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/tight-six-speeds/PROOF.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/tight-six-speeds/README.md)
-- source:
--   Yi, Gill and Bu, Lonely Runner results, Lemma 11.2 and Theorem 11.1(iii); classification of the seven-coordinate critical planes, https://arxiv.org/html/2610.40694v1#S11

import Definitions.hex_13.hex_ec.Def_Prove2MeSevenCoordinateCriticalPlane

open Prove2MeSevenCoordinateCriticalPlane

open scoped BigOperators

theorem Prove2MeSevenCoordinateCriticalPlane.all_critical_planes (w z : Fin 7 → ℤ) (_h : Independent w z) :
    planeLoneliness w z=1/7 ↔
      ∃ (e : Equiv.Perm (Fin 7)) (sign : Fin 7 → Bool),
        plane w z=canonical e sign := by sorry
