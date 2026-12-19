-- Prove2me | Theorems.hex_46.hex_d1.Thm_ProperEqExtensive_Sec4_pureThrough_anc
-- name    : ProperEqExtensive.Sec4.pureThrough_anc
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:43:17.636669+00:00
-- url     : https://prove2.me/theorems/46d1eb7f-cf12-5abf-b41a-49d26efa5265
-- title:
--   Pure strategies through a sequence pass through all its ancestors: $S_\tau\subseteq S_b$ for $b\succeq\tau$
-- statement:
--   Let $X$ be the sequence-form polytope of a tree-form decision problem, $S$ its pure strategies (the $0/1$ points of $X$), and for a sequence $\sigma$ let $S_\sigma=\{s\in S: s[\sigma]=1\}$ be the pure strategies that play to $\sigma$ (Section 4). If $b$ lies on the path from the root to $\tau$ (written $b\succeq\tau$), then every pure strategy that plays to $\tau$ also plays to $b$:
--
--   $$b\succeq\tau\ \Longrightarrow\ S_\tau\subseteq S_b .$$
--
--   Reaching a sequence requires taking every action on the path to it. In sequence form this is the monotonicity $x[\tau]\le x[b]$ for $b\succeq\tau$, which forces $s[b]=1$ whenever $s[\tau]=1$. The sets $S_\sigma$ appear in the analysis of $u^\ast(\sigma)$ and of sequentially proper best responses in Section 4.
--
--   **Formalization Note** The ancestor relation is `TFDP.Anc b τ` (the reflexive-transitive closure of the parent relation), and $S_\sigma$ is `TFDP.pureThrough σ`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 4, pp. 9-10 (PDF pp. 11-12): pure strategies S_sigma playing to sigma; sequence-form constraints (Section 2.1).

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.Sec4

open ProperEqExtensive

theorem pureThrough_anc (T : TFDP) (b τ : Fin T.m) (h : T.Anc b τ) :
    T.pureThrough τ ⊆ T.pureThrough b := by sorry

end ProperEqExtensive.Sec4
