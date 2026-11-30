-- Prove2me | Theorems.hex_01.hex_23.Thm_FrozenGapMechSwap_mech_one_adjacent_swap_no_integer_fixed_point
-- name    : FrozenGapMechSwap.mech_one_adjacent_swap_no_integer_fixed_point
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-29T02:23:02.48953+00:00
-- url     : https://prove2.me/theorems/0123384e-bb82-53bd-9317-68d77e48d417
-- title:
--   One adjacent interchange in an imprimitive mechanical word gives no integral fixed point
-- statement:
--   Let $F_1(x)=(2187x+189)/2048$ and $F_2(x)=(59049x+5103)/65536$, and let $m=\mathrm{mech}(ga,gn,r)$ be the mechanical word of length $gn$ with slope $ga/(gn)$, where $g\ge2$ and $0<a<n$, so that $m$ is the $g$-th power of a word $U$ of length $n$. If two adjacent letters of $m$ at positions $i,i+1$ differ and are interchanged, the composite along the resulting word has no integer fixed point. Proof: rotate the perturbed word so that the interchanged pair starts a block; it becomes a sequence of $g$ blocks, each of the form $x\bar{x}S$ except one of the form $\bar{x}xS$, with $S$ the common remainder. This is a nonconstant arrangement of two one-swap blocks, which has no integer fixed point by the joint carry theorem; rotation preserves integral closure.
-- source:
--   Collatz frozen-gap project (private); rotation/interchange method after K. Knight, Discrete Math. 349 (2026), 114812, and rStation paper 4 v1 (Mahler), Lemma 2 and Corollary 1.

import Mathlib
import Definitions.hex_c9.hex_13.Def_FrozenGapBalancedWords

namespace FrozenGapMechSwap
open BalancedFrozenGap
theorem mech_one_adjacent_swap_no_integer_fixed_point (g a n r i : ℕ) (hg : 2 ≤ g) (ha : 0 < a) (han : a < n) (hi : i + 1 < g * n)
    (hneq : (mech (g * a) (g * n) r)[i]! ≠ (mech (g * a) (g * n) r)[i + 1]!) :
    ¬ ∃ z : ℤ, wordMap ((mech (g * a) (g * n) r).take i ++
      (((mech (g * a) (g * n) r).drop i).take 2).reverse ++
      (mech (g * a) (g * n) r).drop (i + 2)) (z : ℚ) = z := by sorry
end FrozenGapMechSwap
