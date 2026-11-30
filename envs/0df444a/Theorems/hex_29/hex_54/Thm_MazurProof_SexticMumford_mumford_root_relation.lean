-- Prove2me | Theorems.hex_29.hex_54.Thm_MazurProof_SexticMumford_mumford_root_relation
-- name    : MazurProof.SexticMumford.mumford_root_relation
-- status  : Proved
-- author  : @xuanji
-- created : 2026-10-09T03:32:39.028488+00:00
-- url     : https://prove2.me/theorems/2954c7a7-53a2-4735-99b8-eb6277c2af3f
-- title:
--   Mazur 13 port: mumford_root_relation
-- statement:
--   Supporting lemma `mumford_root_relation` (namespace `MazurProof.SexticMumford`).
--
--   This lemma is one step of a machine-checked proof that the genus-two curve $$Y^2 = X^6+4X^5+6X^4+2X^3+X^2+2X+1$$ (a model of $X_1(13)$) has no rational affine points other than the cusps $X\in\{0,-1\}$, which gives the case $N=13$ of Mazur's torsion theorem. The proof is Xiang Huang's Lean development, ported to this Mathlib and split into one node per large lemma; definitions live in the layered entries `MazurN13_L0`, `MazurN13_L1`, ….
-- source:
--   Xiang Huang, FLT fork, https://github.com/xiangyazi24/FLT/blob/51bbb4f/FLT/Assumptions/MazurProof/SexticMumfordIdeal.lean#L32

import Mathlib
import Definitions.hex_7c.hex_49.Def_MazurN13_L0

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open MazurProof MazurProof.SexticMumford
open Polynomial
universe u
variable {K : Type u} [Field K]
variable (M : Model K)

theorem MazurProof.SexticMumford.mumford_root_relation (D : SemiMumford M) : (curvePoly M).eval₂ (Ideal.Quotient.mk (Ideal.span ({D.u} : Set K[X]))) (Ideal.Quotient.mk (Ideal.span ({D.u} : Set K[X])) D.v) = 0 := by sorry
