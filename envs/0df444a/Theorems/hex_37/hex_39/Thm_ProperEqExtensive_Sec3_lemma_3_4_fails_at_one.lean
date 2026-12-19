-- Prove2me | Theorems.hex_37.hex_39.Thm_ProperEqExtensive_Sec3_lemma_3_4_fails_at_one
-- name    : ProperEqExtensive.Sec3.lemma_3_4_fails_at_one
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:21:29.801344+00:00
-- url     : https://prove2.me/theorems/3739a1f9-bd07-53a7-9369-89b03b05d80c
-- title:
--   Lemma 3.4 fails at $y=1$: a tie between $\bot$ and $(0,-1)$
-- statement:
--   Lemma 3.4 of the source fails at $y=1$, the endpoint of player 2's strategy interval.
--
--   In the Partition construction of Theorem 3.3, take $d=1$ and $w=(1)$, so that
--
--   $$X=\{(t,z)\in[0,1]\times\mathbb R:\ |z|\le1-t,\ z\le1-t\},$$
--
--   and
--
--   $$u(t,z,y)=\tilde u(t,z)+\delta(t,z,y),\qquad \tilde u(t,z)=-\tfrac12t+z,\qquad \delta(t,z,y)=\frac{y}{6}(1-z-2t).$$
--
--   Then $\bot=(1,0)$ and $s'=(0,-1)$ are both vertices of $X$. They satisfy
--
--   $$\tilde u(\bot)=-\tfrac12>-1=\tilde u(s'),\qquad\text{but}\qquad u(\bot,1)=u(s',1)=-\tfrac23 .$$
--
--   So the strict conclusion "$u(s,y)>u(s',y)$ for all $y$" of Lemma 3.4 fails at $y=1$. The lemma does hold for $0\le y<1$ (`ProperEqExtensive.Sec3.lemma_3_4`). The source's justification "$0\le\delta\le1/3$" is also inaccurate, since $\delta(\bot,1)=-1/6<0$.
--
--   **Formalization Note** Points are `Fin 2 → ℝ` with coordinate $0$ equal to $t$ and coordinate $1$ equal to $z$. Vertices are `Set.extremePoints ℝ (partX w)`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Lemma 3.4 and its proof, p. 9 (PDF p. 11); utility u defined on p. 8 (PDF p. 10).

import Mathlib
import Definitions.hex_c3.hex_60.Def_ProperEqExtensive_Poly

namespace ProperEqExtensive.Sec3

open ProperEqExtensive

theorem lemma_3_4_fails_at_one :
    ∃ (w : Fin 1 → ℤ) (s s' : Fin 2 → ℝ),
      s ∈ Set.extremePoints ℝ (partX w) ∧ s' ∈ Set.extremePoints ℝ (partX w) ∧
      partUtilde w s' < partUtilde w s ∧ partU w s 1 = partU w s' 1 := by sorry

end ProperEqExtensive.Sec3
