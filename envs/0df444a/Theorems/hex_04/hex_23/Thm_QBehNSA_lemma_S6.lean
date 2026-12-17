-- Prove2me | Theorems.hex_04.hex_23.Thm_QBehNSA_lemma_S6
-- name    : QBehNSA.lemma_S6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:15:26.907058+00:00
-- url     : https://prove2.me/theorems/04236f58-187e-5cd4-b2c1-003dba274b30
-- title:
--   Lemma S6 — a synchronous $p\in\mathcal C_{qc}$ with $F(p,\alpha)=0$ yields four projections summing to $\alpha I$
-- statement:
--   If $p\in\mathcal C_{qc}$ (four inputs, binary outputs) is synchronous and $F(p,\alpha)=0$, where $F(p,\alpha)=\sum_{i,j}p(1,1\mid i,j)-2\alpha\sum_ip(1,1\mid i,i)+\alpha^2$ (S11), then there are four orthogonal projections $P_1,\dots,P_4$ on a nonzero complex Hilbert space $K$ with $\sum_iP_i=\alpha I_K$.
--
--   Differences from the source:
--   - encoding: inputs $i,j\in\{1,2,3,4\}$, outputs $a,b\in\{0,1\}$, $p\in\mathbb R^{64}$ with the Euclidean topology → inputs `Fin 4` $=\{0,\dots,3\}$, outputs `Fin 2`, $p$ a function on `Fin 2 × Fin 2 × Fin 4 × Fin 4` with the product topology; reason: relabelling of the inputs; the product topology on $\mathbb R^{64}$ is the Euclidean topology
--   - encoding: an arbitrary complex Hilbert space in $\mathcal C_{qc}$ → a complete complex inner product space `H : Type` (universe 0); reason: every Hilbert space is unitarily equivalent to $\ell^2(I)$ for a set $I$ in `Type`, so the set is unchanged
-- source:
--   Gao, Ji, Liu, Quantum Behaviors Are Not Semialgebraic, arXiv:2609.18865v1, Lemma S6, p. 8

import Mathlib
import Definitions.hex_38.hex_ef.Def_QBehNSA_Models
import Definitions.hex_28.hex_0b.Def_QBehNSA_Curve

namespace QBehNSA

/-- **Lemma S6.** arXiv:2609.18865v1, Lemma S6, p. 8. If `p ∈ C_qc` (four inputs, binary outputs)
is synchronous and `F(p, α) = 0` (Eq. (S11)), then there are four orthogonal projections on a
nonzero complex Hilbert space `K` with sum `α I`. -/
theorem lemma_S6 (p : Behavior (Fin 4) (Fin 4) 2 2) (hp : p ∈ Cqc (Fin 4) (Fin 4))
    (hsync : Synchronous p) (α : ℝ) (hF : Ffun p α = 0) :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K),
      Nontrivial K ∧ ∃ P : Fin 4 → K →L[ℂ] K,
        (∀ i, IsStarProjection (P i)) ∧ ∑ i, P i = (α : ℂ) • (1 : K →L[ℂ] K) := by sorry

end QBehNSA
