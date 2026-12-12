-- Prove2me | Theorems.hex_20.hex_bf.Thm_P06HornAffineSourceBound
-- name    : P06HornAffineSourceBound
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-12T05:31:32.30741+00:00
-- url     : https://prove2.me/theorems/20bf90ba-bff8-5f21-8500-5e80fa7e0085
-- title:
--   An explicit ordinary IPS bound for Horn constraints with a small affine row basis
-- statement:
--   Let $H$ be any finite squarefree Horn system over $n$ variables, and $A$ any finite system of affine equations over $\mathbb F_2$. Let $B$ consist of $r$ actual equations of $A$ whose simultaneous satisfaction implies every equation of $A$. If $H$ and $A$ have no common Boolean solution, then the ordinary polynomial $1$ is a sum of at most $(n+1+2r)(n+1)^r$ monomial multiples of real Horn, affine and Boolean generators. Every source term has degree at most $n+1+r$, counting its one generator slot. In particular the bound is polynomial for fixed $r$ without bounding the Horn or affine row widths.
-- source:
--   Horn closure and affine-indicator source certificates, 12 December 2026. The statement uses a supplied subfamily of original equations and explicit term and degree counts.

import Definitions.hex_b9.hex_85.Def_P06HornAffine

theorem P06HornAffineSourceBound : ∀ (n : Nat) (H : P06HornAffine.Horn n) (A B : P06HornAffine.Rows n),
    P06HornAffine.Basis A B → P06HornAffine.Inconsistent H A →
    P06HornAffine.cert H A (n+1+B.length) ((B.length+n+1+B.length)*(n+1)^B.length) 1 := by sorry
