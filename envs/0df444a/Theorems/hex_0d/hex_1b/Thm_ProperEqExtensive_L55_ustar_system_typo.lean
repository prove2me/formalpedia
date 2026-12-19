-- Prove2me | Theorems.hex_0d.hex_1b.Thm_ProperEqExtensive_L55_ustar_system_typo
-- name    : ProperEqExtensive.L55.ustar_system_typo
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:03:14.284383+00:00
-- url     : https://prove2.me/theorems/0d1bbc36-7a5a-5bdb-a973-8c49ba8271c5
-- title:
--   Lemma 5.5: the printed $u^*$ system omits $u_i[\sigma']$
-- statement:
--   This records that the bottom-up system for $u^*_i[\sigma,\cdot]$ in the polymatrix LCP of Lemma 5.5, read literally, does not compute the values $u^*_i[\sigma]$ of Section 4: the vector $u_i=A_ix_{-i}$ never enters the system.
--
--   As printed, the system for a sequence-form strategy set (tree-form decision problem) with sequences $\Sigma_i$ and decision points $\mathcal J_i$ is
--   $$u^*_i[\sigma,\sigma']=\sum_{j\in C_{\sigma'}}u^*_i[\sigma,j],\qquad u^*_i[\sigma,j]=u^*_i[\sigma,ja]\ \ (ja\preceq\sigma),\qquad u^*_i[\sigma,j]=\max_{a\in A_j}u^*_i[\sigma,ja]\ \ (j\not\preceq\sigma),$$
--   with $u^*_i[\sigma,\varnothing]$ meant to equal $u^*_i[\sigma]$, the best utility among pure strategies playing to $\sigma$.
--
--   The theorem states: there are a tree-form decision problem and a utility vector $u$ such that every pair of tables $W_s[\sigma,\sigma']$, $W_d[\sigma,j]$ satisfying
--   1. $W_s[\sigma,\sigma']=\sum_{j\in C_{\sigma'}}W_d[\sigma,j]$ for all $\sigma,\sigma'$, and
--   2. for all $\sigma,j$ there is $a\in A_j$ with $W_d[\sigma,j]=W_s[\sigma,ja]$,
--
--   has some $\sigma$ with $W_s[\sigma,\varnothing]\ne u^*[\sigma]$. Condition 2 is implied by both the second and third constraint families, so every solution of the printed system is covered.
--
--   The witness is the decision problem with one decision point $j$ below the root, with actions giving sequences $\sigma_1,\sigma_2$, and $u=(0,1,0)$. Then $u^*[\sigma_1]=1$, while the system forces $W_s[\cdot,\sigma_1]=W_s[\cdot,\sigma_2]=0$ (no decision point below them) and hence $W_s[\sigma_1,\varnothing]=0$.
--
--   The intended system adds the immediate utility of $\sigma'$: $u^*_i[\sigma,\sigma']=u_i[\sigma']+\sum_{j\in C_{\sigma'}}u^*_i[\sigma,j]$.
--
--   **Formalization Note** `TFDP` is the platform's tree-form decision problem with sequences `Fin m`, root sequence `root` (the empty sequence $\varnothing$), decision points `Fin k` with parent sequences `parent j`, and action sets `acts j`. `T.ustar u σ` is the supremum of $\langle u,x\rangle$ over pure strategies $x$ with $x[\sigma]=1$.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), proof of Lemma 5.5 (LCP for extensive-form polymatrix games), p. 15 (PDF p. 17).

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.L55

open ProperEqExtensive

theorem ustar_system_typo :
    ∃ (T : TFDP) (u : Fin T.m → ℝ), ∀ (Ws : Fin T.m → Fin T.m → ℝ) (Wd : Fin T.m → Fin T.k → ℝ),
      (∀ σ σ', Ws σ σ' = ∑ j ∈ Finset.univ.filter (fun j => T.parent j = σ'), Wd σ j) →
      (∀ σ j, ∃ a ∈ T.acts j, Wd σ j = Ws σ a) →
      ∃ σ, Ws σ T.root ≠ T.ustar u σ := by sorry

end ProperEqExtensive.L55
