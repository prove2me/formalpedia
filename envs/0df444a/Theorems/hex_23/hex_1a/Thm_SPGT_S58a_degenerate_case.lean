-- Prove2me | Theorems.hex_23.hex_1a.Thm_SPGT_S58a_degenerate_case
-- name    : SPGT.S58a.degenerate_case
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:15:09.873184+00:00
-- url     : https://prove2.me/theorems/231a9fb5-d661-54b9-b1e1-d9669a650ed8
-- title:
--   CRST 5.3: the degenerate case
-- statement:
--   Let $J$ be a 3-connected graph and let $\ell$ be a bipartite weight on $J$. That is, $\ell(uv)=\ell(vu)\ge 1$ for every edge $uv$, and there is $\mathrm{col}:V(J)\to\mathbb Z/2$ with $\mathrm{col}(u)+\mathrm{col}(v)\equiv\ell(uv)\pmod 2$. Equivalently, the subdivision $H$ of $J$ in which each edge $uv$ becomes a path of length $\ell(uv)$ is bipartite.
--
--   Suppose $J$ contains a subdivision of $K_4$ that is degenerate for $\ell$: some four of its paths form a cycle through the four branch vertices and each has weighted length $1$. Then one of the following holds.
--
--   1. $J\cong K_{3,3}$ and $\ell(uv)=1$ for every edge, so $H=K_{3,3}$.
--   2. $J\cong K_4$.
--   3. $J$ contains a subdivision of $K_4$ that is nondegenerate for $\ell$.
--
--   This is the main part of the proof of CRST 5.3, transported from the subdivision $H$ to $J$ itself. The degenerate subdivision yields the tracks $P$, $Q$ and the edges $p_1q_1,p_1q_n,p_mq_1,p_mq_n$ of the source's proof, and the remaining argument finds either a $K_{3,3}$ in $H$ or a nondegenerate subdivision.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Annals of Math. 164 (2006) 51-229, Section 5, statement 5.3 and its proof (pp. 74-75); definition of degenerate appearance (p. 72).

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_92.hex_70.Def_SPGT_S58a

namespace SPGT.S58a

theorem degenerate_case {W : Type*} [Fintype W] [DecidableEq W] (J : SimpleGraph W)
    (hJ : IsThreeConn J) (ℓ : W → W → ℕ) (hℓ : IsBipWeight J ℓ) (φ : Fin 4 → W)
    (T : Fin 4 → Fin 4 → List W) (hK : IsK4Sub J φ T) (hdeg : IsDegenK4Sub ℓ T) :
    (IsK33Graph J ∧ ∀ u v, J.Adj u v → ℓ u v = 1) ∨ IsK4Graph J ∨
      ∃ (φ' : Fin 4 → W) (T' : Fin 4 → Fin 4 → List W), IsK4Sub J φ' T' ∧ ¬ IsDegenK4Sub ℓ T' := by
  sorry

end SPGT.S58a
