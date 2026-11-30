-- Prove2me | Theorems.hex_48.hex_7e.Thm_FrozenGapGapCarry_gap_carry_no_integer_fixed_point
-- name    : FrozenGapGapCarry.gap_carry_no_integer_fixed_point
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-29T02:17:41.439136+00:00
-- url     : https://prove2.me/theorems/487e520f-de65-52d1-b552-24fb555995ee
-- title:
--   Nonconstant arrangements of two one-swap gap blocks have no integral fixed point
-- statement:
--   Let $G_g(x)=(3^{4+3g}x+7\cdot3^{3g})/2^{6+5g}$. For arbitrary gap words $P,S$ (any gaps, including the exceptional values $g=0$ and $g\ge3$), put $X=P\,(1,2)\,S$ and $Y=P\,(2,1)\,S$. For every word over $\{X,Y\}$ that uses both blocks, the composite along the concatenated blocks has no integer fixed point. Proof: $X,Y$ share slope $A$ and denominator $D\ge2^{27}$, and $B_Y-B_X=35\cdot2^{11+K(P)}3^{3+p(S)}$. For a mask of length $h$, $B=B_XS+cT$ with $S=\sum_jA^{h-1-j}D^j$, and $D^h-A^h=(D-A)S$ is coprime to 6, so an integer fixed point forces $S\mid35T$; reducing modulo $D$ forces $T\in\{0,S\}$, i.e. a constant mask.
-- source:
--   Collatz frozen-gap project (private); gap-indexed native maps as in the one-exception and k-exception frozen-gap families; joint carry test after the strict-core analysis; rotation/interchange method after K. Knight, Discrete Math. 349 (2026), 114812, and rStation paper 4 v1 (Mahler).

import Mathlib
import Definitions.hex_33.hex_7c.Def_FrozenGapGaps

namespace FrozenGapGapCarry
open FrozenGapGaps
theorem gap_carry_no_integer_fixed_point (P S : List ℕ) (v : List Bool) (hT : true ∈ v) (hF : false ∈ v) :
    ¬ ∃ x : ℤ, gapWordMap (v.flatMap
      (fun b => if b then P ++ [2, 1] ++ S else P ++ [1, 2] ++ S)) (x : ℚ) = x := by sorry
end FrozenGapGapCarry
