-- Prove2me | Theorems.hex_1e.hex_e1.Thm_AgnosticTNS_Aux_RS_rooted_subtree_params
-- name    : AgnosticTNS.Aux.RS.rooted_subtree_params
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:45:45.665551+00:00
-- url     : https://prove2.me/theorems/1ee1884f-d259-5107-8a18-42147c7bac8c
-- title:
--   Parameters of the rooted-subtree learning sequence of a tree
-- statement:
--   Let $T=([n],E)$ be a tree on $n\ge 2$ vertices, $\ell$ a leaf of $T$, $d\ge 2$, $\chi\ge 1$ and $\epsilon,\vartheta\in(0,1]$. Put $u=\min\{\epsilon,\vartheta\}$,
--
--   $$
--   X=\frac{2048\,n^2\chi}{u^2},\qquad p_T=\max\{1,\lceil\log_d \lceil X\rceil\rceil\},
--   $$
--
--   and let $b_\ell$ be the maximum number of children of a vertex when $T$ is rooted at $\ell$ (the children of $v$ are its neighbours $w$ with $\mathrm{dist}(\ell,w)=\mathrm{dist}(\ell,v)+1$). Then:
--
--   1. There is a rooted-subtree learning sequence for $T$ rooted at $\ell$: one step per vertex, step $k$ introduces its vertex $v_k$ ($F_k=\{v_k\}$), $S_k$ is the subtree of $v_k$, and the children of step $k$ are the steps of the children of $v_k$.
--   2. For every such learning sequence: $L=n$; every rank bound satisfies $r_i=\chi^{|\mathrm{cut}_T(S_i)|}\le\chi$ and $r_L=1$; every residual size satisfies $p_i\le p_T$ (Eq. (5.4)); and every active-subsystem bound satisfies $a^{\mathrm{agn}}_i\le 1+b_\ell\,p_T$ (Eq. (5.5)).
--   3. $d^{p_T}\le d\,X$ (Eq. (5.7)).
--
--   Here $p_i$, $\Lambda_i$, $\alpha$ and $a^{\mathrm{agn}}_i$ are the parameters of Section 3.2 evaluated at $\epsilon,\vartheta$. These are the parameter estimates through which Corollaries 5.1 and 5.2 follow from Theorem 3.6 and Corollary 3.7.
--
--   **Formalization Note** The ceiling $\lceil\log_d\lceil X\rceil\rceil$ is `Nat.clog d ⌈X⌉₊`, as in the published statement of Corollary 5.1; $b_\ell$ is written out as the supremum of the children counts (the quantity minimised over leaves in `leafBranching`). The leaf hypothesis is the paper's setting; the bounds hold for any root.
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), proof of Corollary 5.1 and Corollary 5.2, pp.39–40, eqs. (5.3)–(5.5), (5.7)

import Mathlib
import Definitions.hex_95.hex_26.Def_AgnosticTNS_IsRootedSubtreeSeq
import Definitions.hex_36.hex_31.Def_AgnosticTNS_LearningSequence_root
import Definitions.hex_1c.hex_19.Def_AgnosticTNS_pP
import Definitions.hex_d7.hex_8b.Def_AgnosticTNS_aAgn
import Definitions.hex_1a.hex_2d.Def_AgnosticTNS_rr
open Classical

namespace AgnosticTNS.Aux.RS

theorem rooted_subtree_params (n d χ : ℕ) (T : SimpleGraph (Fin n)) (ℓ : Fin n) (ε ϑ : ℝ)
    (hn : 2 ≤ n) (hT : T.IsTree) (hℓ : T.degree ℓ = 1) (hd : 2 ≤ d) (hχ : 1 ≤ χ)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hϑ : 0 < ϑ) (hϑ1 : ϑ ≤ 1) :
    (∃ Ls : LearningSequence n, IsRootedSubtreeSeq T ℓ Ls) ∧
    (∀ Ls : LearningSequence n, IsRootedSubtreeSeq T ℓ Ls →
      Ls.L = n ∧ (∀ i, rr T χ Ls i ≤ χ) ∧ rr T χ Ls Ls.root = 1 ∧
      (∀ i, pP d T χ Ls ε ϑ i ≤ max 1 (Nat.clog d ⌈2048 * (n : ℝ) ^ 2 * χ / (min ε ϑ) ^ 2⌉₊)) ∧
      (∀ i, aAgn d T χ Ls ε ϑ i ≤ 1 + (Finset.univ.sup fun v =>
          (Finset.univ.filter fun u => T.Adj v u ∧ T.dist ℓ u = T.dist ℓ v + 1).card) *
          max 1 (Nat.clog d ⌈2048 * (n : ℝ) ^ 2 * χ / (min ε ϑ) ^ 2⌉₊))) ∧
    (d : ℝ) ^ max 1 (Nat.clog d ⌈2048 * (n : ℝ) ^ 2 * χ / (min ε ϑ) ^ 2⌉₊) ≤
      d * (2048 * (n : ℝ) ^ 2 * χ / (min ε ϑ) ^ 2) := by sorry

end AgnosticTNS.Aux.RS
