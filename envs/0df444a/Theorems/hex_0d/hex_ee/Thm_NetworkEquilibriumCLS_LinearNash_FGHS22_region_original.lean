-- Prove2me | Theorems.hex_0d.hex_ee.Thm_NetworkEquilibriumCLS_LinearNash_FGHS22_region_original
-- name    : NetworkEquilibriumCLS.LinearNash.FGHS22.region_original
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T12:02:51.341547+00:00
-- url     : https://prove2.me/theorems/0dee62b8-99db-5b76-9663-d45d82b46018
-- title:
--   Solution regions yield solutions of the original Either-Solution instance (FGHS22 §4.1)
-- statement:
--   Let $I=(n,m,S,P,C)$ be an abstract instance of Either-Solution(End-of-Line, Iter) with $S(1)\neq1$, and let $K=16U$, $c=8U$ ($U=2^m$) be the side parameters of the FGHS22 gradient-descent construction. Suppose the unit square $[X,X+1]\times[Y,Y+1]$, $X,Y\in\mathbb Z$, lies in a solution region of the construction (a big square of an End-of-Line solution of the preprocessed instance, or a medium square of an Iter solution of the preprocessed instance in a labyrinth of type LA or LB). Put
--
--   $$v=\lfloor X/K\rfloor+1,\qquad u_1=\Big\lfloor\frac{Y-\lfloor X/K\rfloor K-c-2}{4}\Big\rfloor+1,\qquad u_2=\Big\lfloor\frac{\lfloor X/K\rfloor K+K-c-3-Y}{4}\Big\rfloor+1.$$
--
--   Then the *original* instance has a solution at one of these candidates:
--
--   1. $v$ is an End-of-Line witness of the original graph: $P(S(v))\neq v$, or $S(P(v))\neq v$ and $v\neq1$; or
--   2. for some $u\in\{u_1,u_2\}$, either $C(C(u))<C(u)$ (so $C(u)$ is an Iter solution) or $u<C(u)$ and $C(C(u))=C(u)$ (so $u$ is an Iter solution).
--
--   This is the complete solution-extraction step of the reduction from Either-Solution(End-of-Line, Iter) to 2D-KKT (FGHS22 §4.1): from a KKT point located in a solution region, a constant number of floor divisions and circuit evaluations recover a solution of the input instance.
-- source:
--   Fearnley, Goldberg, Hollender, Savani, The Complexity of Gradient Descent: CLS = PPAD ∩ PLS, J. ACM 70(1):7 (2022), arXiv:2011.01929, Section 4.1.1 (preprocessing) and Sections 4.1.5-4.1.6 (solution regions, extracting solutions), pp.33-41

import Mathlib
import Definitions.hex_5f.hex_43.Def_NetworkEquilibriumCLS_LinearNash_FGHS22Construction

namespace NetworkEquilibriumCLS.LinearNash.FGHS22

theorem region_original (I : AbsInst) (hS1 : I.S 1 ≠ 1) (X Y : ℤ) (h : I.CellInRegion X Y) :
    (I.P (I.S (X / I.K + 1).toNat) ≠ (X / I.K + 1).toNat ∨
      (I.S (I.P (X / I.K + 1).toNat) ≠ (X / I.K + 1).toNat ∧ (X / I.K + 1).toNat ≠ 1)) ∨
    ∃ u : ℕ, (u = ((Y - X / I.K * I.K - I.c - 2) / 4 + 1).toNat ∨
        u = ((X / I.K * I.K + I.K - I.c - 3 - Y) / 4 + 1).toNat) ∧
      (I.C (I.C u) < I.C u ∨ (u < I.C u ∧ I.C (I.C u) = I.C u)) := by sorry

end NetworkEquilibriumCLS.LinearNash.FGHS22
