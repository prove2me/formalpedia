-- Prove2me | Theorems.hex_34.hex_55.Thm_LL_Decomp587h_r2j10_short
-- name    : LL_Decomp587h.r2j10_short
-- status  : Proved
-- author  : @sthubbar
-- created : 2026-11-18T01:11:31.422193+00:00
-- url     : https://prove2.me/theorems/34554ec1-1520-411b-b82f-c387e9f4aa8b
-- title:
--   Bound for $I_{2,10}$ in Table 1 row three on $2\le\varphi\le7/2$
-- statement:
--   Let $\omega:\mathbb R\to\mathbb R$ be a Buchstab function in the sense above, extended by $\omega(u)=0$ for $u<1$. For every real $\varphi$ with $2\le\varphi\le7/2$, the integral of $\omega\bigl((\varphi-x_0-x_1-x_2)/x_1\bigr)/(x_0x_1x_2\cdot x_1)$ over the set $D$ of $(x_0,x_1,x_2)\in\mathbb R^3$ with $x_0\le\dots\le x_2$ and each $x_j$ between the $j$th lower and upper endpoint is at most $3714811/500000000\approx0.0074296$. The box has lower endpoints $(100/357,100/357,100/287)$ and upper endpoints $(100/287,100/287,5/12)$, given by the definitions r2j10_lo and r2j10_hi. This is the Buchstab integral with $n=1$, the term $I_{2,10}$ of Table 1 row three.
-- source:
--   J. Wu, Chen's double sieve, Goldbach's conjecture and the twin prime problem, Acta Arith. 114, 2004, 215-273, Lemma 5.2 page 26 and Table 1 row three page 30 of arXiv 0705.1652.

import Mathlib
import Definitions.hex_e0.hex_b4.Def_LL_Decomp587h_IsBuchstab
import Definitions.hex_4a.hex_d3.Def_LL_Decomp587h_ZeroBelowOne
import Definitions.hex_84.hex_e8.Def_LL_Decomp587h_buchstabIntegral
import Definitions.hex_81.hex_d5.Def_LL_Decomp587h_r2j10_lo
import Definitions.hex_8d.hex_ff.Def_LL_Decomp587h_r2j10_hi

open Real Set Finset MeasureTheory

namespace LL_Decomp587h
theorem r2j10_short {ω : ℝ → ℝ} (hω : IsBuchstab ω) (hz : ZeroBelowOne ω)
    {φ : ℝ} (hφ : 2 ≤ φ) (hφtop : φ ≤ (7 / 2 : ℝ)) :
    buchstabIntegral ω 1 (fun j => (r2j10_lo j : ℝ)) (fun j => (r2j10_hi j : ℝ)) φ ≤ ((3714811 / 500000000) : ℝ) := by sorry
end LL_Decomp587h
