-- Prove2me | Theorems.hex_2c.hex_f5.Thm_ProperEqExtensive_Sec3_lemma_3_4
-- name    : ProperEqExtensive.Sec3.lemma_3_4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:19:04.815399+00:00
-- url     : https://prove2.me/theorems/2cf5d834-35ff-575e-a484-7e63506c768c
-- title:
--   Lemma 3.4: $\tilde u(s)>\tilde u(s')\Rightarrow u(s,y)>u(s',y)$ for $0\le y<1$
-- statement:
--   This is Lemma 3.4 of the Partition reduction, for $y\in[0,1)$.
--
--   Let $w\in\mathbb Z^d$ and let
--
--   $$X=\{(t,z)\in[0,1]\times\mathbb R^d:\ \|z\|_\infty\le1-t,\ \langle w,z\rangle\le1-t\}.$$
--
--   The common utility of the two-player game is $u(s,y)=\tilde u(s)+\delta(s,y)$, where
--
--   $$\tilde u(t,z)=-\tfrac12 t+\langle w,z\rangle,\qquad \delta(t,z,y)=\frac{y}{3(1+\|w\|_1)}\bigl(1-\langle w,z\rangle-2t\bigr).$$
--
--   Let $s,s'$ be vertices of $X$ with $\tilde u(s)>\tilde u(s')$, and let $0\le y<1$. Then
--
--   $$u(s,y)>u(s',y).$$
--
--   So player 1's ordering of its pure strategies (the vertices of $X$) under $u(\cdot,y)$ refines the ordering by $\tilde u$, independently of player 2's mixed strategy $y$. The proof of Theorem 3.3 uses this fact freely.
--
--   The source states the lemma "for all $y$" and justifies it by "$0\le\delta\le1/3$". Neither holds exactly. First, $\delta(\bot,y)=-y/(3(1+\|w\|_1))<0$ for $y>0$. Second, for $d=1$, $w=(1)$ and $y=1$, the vertices $\bot=(1,0)$ and $(0,-1)$ have $\tilde u=-\tfrac12>-1$ but equal utilities $u=-\tfrac23$. Strictness therefore needs $y<1$, and the statement here is restricted to that range.
--
--   **Formalization Note** Points are `Fin (d+1) → ℝ` with coordinate $0$ equal to $t$. Vertices are `Set.extremePoints ℝ (partX w)`, and $\tilde u$ and $u$ are `partUtilde` and `partU`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Lemma 3.4, p. 9 (PDF p. 11).

import Mathlib
import Definitions.hex_c3.hex_60.Def_ProperEqExtensive_Poly

namespace ProperEqExtensive.Sec3

open ProperEqExtensive

theorem lemma_3_4 {d : ℕ} (w : Fin d → ℤ) (s s' : Fin (d + 1) → ℝ)
    (hs : s ∈ Set.extremePoints ℝ (partX w)) (hs' : s' ∈ Set.extremePoints ℝ (partX w))
    (hu : partUtilde w s' < partUtilde w s) (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y < 1) :
    partU w s' y < partU w s y := by sorry

end ProperEqExtensive.Sec3
