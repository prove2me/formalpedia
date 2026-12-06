-- Prove2me | Theorems.hex_43.hex_26.Thm_PvsNP_asynchronous_periodic_marker_merge_slp_lower
-- name    : PvsNP.asynchronous_periodic_marker_merge_slp_lower
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T17:39:27.652596+00:00
-- url     : https://prove2.me/theorems/4326c873-ad62-59ec-abe5-9c72cfa7606d
-- title:
--   An asynchronous periodic merge forces many concatenation rules
-- statement:
--   In each of C blocks of length C, a controller stalls on the first step and advances on all later steps. An advance is marked if its zero-based ordinal among advances is a multiple of C. Every straight-line concatenation grammar that generates this ternary action word has at least C minus one rules.
-- source:
--   Explicit periodic schedule with a periodic source track; consecutive-marker gaps.

import Mathlib

theorem PvsNP.asynchronous_periodic_marker_merge_slp_lower (C g : ℕ) (expand : Fin g → List (Fin 3))
    (leftChild rightChild : Fin g → Fin g)
    (rules : ∀ i, (expand i).length ≤ 1 ∨
      (leftChild i).val < i.val ∧ (rightChild i).val < i.val ∧
        expand i = expand (leftChild i) ++ expand (rightChild i)) (root : Fin g)
    (correct : expand root = (List.range C).flatMap (fun x =>
      List.ofFn (fun y : Fin C =>
        if y.val = 0 then 0
        else if (x * (C - 1) + y.val - 1) % C = 0 then 2 else 1))) :
    C - 1 ≤ g := by sorry
