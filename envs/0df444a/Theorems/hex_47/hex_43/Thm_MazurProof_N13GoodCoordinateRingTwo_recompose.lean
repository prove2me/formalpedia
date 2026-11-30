-- Prove2me | Theorems.hex_47.hex_43.Thm_MazurProof_N13GoodCoordinateRingTwo_recompose
-- name    : MazurProof.N13GoodCoordinateRingTwo.recompose
-- status  : Proved
-- author  : @xuanji
-- created : 2026-10-09T03:27:51.956766+00:00
-- url     : https://prove2.me/theorems/4743e168-2b1f-4844-bfc5-89c173a15b4e
-- title:
--   Mazur 13 port: recompose
-- statement:
--   Every coordinate-ring element has a unique rank-two expression.
--
--   This lemma is one step of a machine-checked proof that the genus-two curve $$Y^2 = X^6+4X^5+6X^4+2X^3+X^2+2X+1$$ (a model of $X_1(13)$) has no rational affine points other than the cusps $X\in\{0,-1\}$, which gives the case $N=13$ of Mazur's torsion theorem. The proof is Xiang Huang's Lean development, ported to this Mathlib and split into one node per large lemma; definitions live in the layered entries `MazurN13_L0`, `MazurN13_L1`, ….
-- source:
--   Xiang Huang, FLT fork, https://github.com/xiangyazi24/FLT/blob/51bbb4f/FLT/Assumptions/MazurProof/N13GoodCoordinateRingTwo.lean#L301

import Mathlib
import Definitions.hex_7c.hex_49.Def_MazurN13_L0

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open MazurProof MazurProof.N13GoodCoordinateRingTwo
open Polynomial
open FractionalIdeal (coeIdeal_mul)
open scoped nonZeroDivisors

theorem MazurProof.N13GoodCoordinateRingTwo.recompose (z : CoordinateRing) : xClass (coeff0 z) + xClass (coeffY z) * yClass = z := by sorry
