-- Prove2me | Theorems.hex_1b.hex_a0.Thm_MetricSelfDualCompletion_Completion_Host_AG_ag_rows_dual_good
-- name    : MetricSelfDualCompletion.Completion.Host.AG.ag_rows_dual_good
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:03:06.924561+00:00
-- url     : https://prove2.me/theorems/1ba0b5b4-fa16-5608-88ad-3aef59e85c54
-- title:
--   The explicit AG row codes over $\mathbb F_{256}$ and their duals have relative distance $\ge 1/5$
-- statement:
--   Let $h\ge1$ and let $\mathrm{Pt}_h$ be the set of good points of the height-$h$ second Garcia–Stichtenoth tower over $\mathbb F_{256}$ ($q=16$), as in the definition `AGRows`. Let $\mathrm{agCode}_h\subseteq\mathbb F_{256}^{\mathrm{Pt}_h}$ be the span of the explicit rows $\mathrm{agRow}_{(i,a,j)}$, where $i<120$, $a\in\{0,\dots,15\}^h$ and $j<Q^*=16^{\lfloor h/4\rfloor+3}$. Then:
--
--   1. $|\mathrm{Pt}_h| = 240\cdot 16^h$;
--   2. every nonzero word of $\mathrm{agCode}_h$ has Hamming weight at least $\tfrac15\cdot 240\cdot16^h$;
--   3. every nonzero word of the dual code $\mathrm{agCode}_h^{\perp}$ (standard dot product) has Hamming weight at least $\tfrac15\cdot 240\cdot16^h$.
--
--   The row values are the values $x_0^i\,C(x_0^jm_a)(P)$ of Cartier-contracted standard monomials, where $C$ is the $\kappa$-fold $x_0$-adic Cartier coefficient map. Every function of a Riemann–Roch space $L(119\,(x_0)_\infty-B)$ is a combination of these generators, which bounds the dual distance. Trace duality shows the code is orthogonal to a weighted Riemann–Roch code of the same kind, which bounds the distance. Here $B$ is a correction divisor of degree at most $18\cdot16^h$ supported over $x_0^{16}=x_0$ and $x_0=\infty$, and the genus of the tower is below $16\cdot16^h+2$. This yields explicit dual-good codes over a constant field of characteristic $2$.
-- source:
--   Garcia–Stichtenoth second tower (J. Number Theory 61 (1996)); AG duality bounds (Stichtenoth, Algebraic Function Fields and Codes, Thm 2.2.2, 2.2.7); Cartier-extraction sandwich (Chao–Liu–Li–Ma–Wang, Quasilinear Encoding via Short Cartier Bases, §3)

import Mathlib
import Definitions.hex_d5.hex_c9.Def_MetricSelfDualCompletion_Completion_Host_FieldCodes
import Definitions.hex_dc.hex_12.Def_MetricSelfDualCompletion_Completion_Host_AGRows

namespace MetricSelfDualCompletion.Completion.Host.AG
open QEC.Coding
open Classical in
theorem ag_rows_dual_good (h : ℕ) (hh : 1 ≤ h) :
    Fintype.card (Pt h) = 240 * 16 ^ h ∧
      HasMinDistK (agCode h) ((1 / 5 : ℝ) * (240 * 16 ^ h : ℕ)) ∧
      HasMinDistK (codeDualK (agCode h)) ((1 / 5 : ℝ) * (240 * 16 ^ h : ℕ)) := by sorry
end MetricSelfDualCompletion.Completion.Host.AG
