-- Prove2me | Theorems.hex_07.hex_bf.Thm_TCS500_Atlas_TCS7177
-- name    : TCS500.Atlas.TCS7177
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:49:58.833689+00:00
-- url     : https://prove2.me/theorems/07bfe288-57c6-5a2d-98d3-c32d7b1cddf0
-- title:
--   \(1/3\)–\(2/3\) conjecture (TCS-7177)
-- statement:
--   For every integer $n\ge 2$ and every partial order $P=([n],\le _{P})$ that is not a total order, do there exist incomparable elements $x,y\in [n]$ such that $e(P)/3\le e_{P}(x,y)\le 2e(P)/3$?
--
--   For an integer $n\ge2$, write $[n]=\{1,\ldots,n\}$. A partial order $\le_P$ is a reflexive, antisymmetric, transitive binary relation on $[n]$. Distinct elements $x,y$ are incomparable if neither $x\le_P y$ nor $y\le_P x$; a total order has no incomparable pair. A linear extension is a bijection $L:[n]\to[n]$ such that $L(a)<L(b)$ whenever $a\le_P b$ and $a\ne b$. Let $E(P)$ be the finite nonempty set of all linear extensions, $e(P)=|E(P)|$, and $e_P(x,y)=|\{L\in E(P):L(x)<L(y)\}|$. Probabilities use the uniform distribution on the entire set $E(P)$, so $\Pr[L(x)<L(y)]=e_P(x,y)/e(P)$. The endpoints $1/3$ and $2/3$ are included. The pair may depend on the full finite order; there is no algorithmic or representation restriction. In the context, width is the largest size of a set of pairwise incomparable elements, height the largest size of a totally ordered subset, and the cover graph joins $x,y$ if one is strictly below the other with no element strictly between them. The balance constant is $\beta(P)=\max_{x\ne y}\min\{e_P(x,y),e_P(y,x)\}/e(P)$.
--
--   Give a complete Lean-checked proof that every finite non-total partial order has an incomparable pair with $e(P)/3\le e_P(x,y)\le2e(P)/3$, or a complete Lean-checked refutation: a finite non-total order for which every incomparable pair violates that closed interval. All extension counts and probabilities must use the full set of linear extensions defined here.
-- source:
--   TCS-7177, \(1/3\)–\(2/3\) conjecture, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7177. Graham Brightwell; Stefan Felsner; William T. Trotter Balancing pairs and the cross product conjecture, Order 12 (1995), pp. 327–349; general balance lower bound (5−√5)/10 https://trotter.math.gatech.edu/papers/97.pdf. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/Extremal.lean (TCS500.Full.D.balanceOrder).

import Definitions.hex_1c.hex_7f.Def_TCS500_D_Combinatorics

theorem TCS500.Atlas.TCS7177 :
    TCS500.Full.D.balanceOrder := by sorry
