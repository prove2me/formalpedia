-- Prove2me | Theorems.hex_25.hex_93.Thm_NetworkEquilibriumCLS_LinearNash_NetEOL_penalty_to_lag
-- name    : NetworkEquilibriumCLS.LinearNash.NetEOL.penalty_to_lag
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:35:47.278686+00:00
-- url     : https://prove2.me/theorems/2593f576-98dd-5a5c-a31a-95bd8738da56
-- title:
--   Approximate KKT points of the penalised potential give approximate KKT points of the box Lagrangian
-- statement:
--   Let $G$ be a valid linear network congestion game ($n$ players, $V$ vertices, $E$ edges, $\alpha_e\ge0$, and every player has an $s_i$–$t_i$ path). Let $z\in[0,1]^{n\times E}$ be a rational $\varepsilon_q/2$-KKT point of the penalised potential $p_M$. Let $w$ be the snapped Lagrangian point: the flows of $z$ together with $\tilde\pi_{iv}=\tfrac12+M(Az_i-b_i)_v/(2B)$, rounded to the grid $\tfrac1S\mathbb Z$. Then
--
--   1. $w$ is an $\varepsilon_q$-KKT point of the box Lagrangian $q_B$;
--   2. every multiplier coordinate satisfies $\tfrac14\le w_{\tilde\pi_{iv}}\le\tfrac34$.
--
--   The key estimate is that the multipliers $\pi_{iv}=M(Az_i-b_i)_v$ satisfy $|\pi_{iv}|\le\pi_{\max}=V(c_{\max}+1)$ independently of $M$. Suppose not. Then some level set $S=\{v:\pi_{iv}>\theta\}$ with $\theta\ge0$ has a gap larger than $c_{\max}+1$ below it. Edges leaving $S$ have reduced cost above the tolerance and carry no flow; edges entering $S$ carry flow $1$. Summing $(Az_i-b_i)_v$ over $S$ then contradicts the existence of an $s_i$–$t_i$ path, and the bottom level sets are handled symmetrically. With this bound the multiplier gradients $2B\pi/M$ are below $\varepsilon_q/2$, the flow gradients coincide with those of $p_M$, and snapping perturbs every gradient by at most $\varepsilon_q/4$.
-- source:
--   Membership of linear network congestion games in PPAD, cited in §5 (Proof of Theorem 5.1: 'Membership in CLS is known from existing results [Daskalakis–Papadimitriou 2011; Filos-Ratsikas–Hansen–Høgh–Hollender 2024]') of the mission paper; exact rounding after Etessami–Yannakakis 2010 as in FGHS25 Lemma A.1

import Mathlib
import Definitions.hex_a0.hex_b7.Def_NetworkEquilibriumCLS_LinearNash_NetEOL

namespace NetworkEquilibriumCLS.LinearNash.NetEOL

theorem penalty_to_lag (G : Network) (hG : NetworkValid G) (z : Fin (G.players * G.edges) → ℚ)
    (hz : ApproxQuadraticKKT (penaltyQuad G (mPen G)) ((epsQ G / 2 : ℚ) : ℝ) (fun a => (z a : ℝ))) :
    ApproxQuadraticKKT (lagQuad G (bQ G)) (epsQ G : ℝ) (fun k => (lagSnap G z k : ℝ)) ∧
    ∀ i v, 1 / 4 ≤ lagSnap G z (pIdx G i v) ∧ lagSnap G z (pIdx G i v) ≤ 3 / 4 := by sorry

end NetworkEquilibriumCLS.LinearNash.NetEOL
