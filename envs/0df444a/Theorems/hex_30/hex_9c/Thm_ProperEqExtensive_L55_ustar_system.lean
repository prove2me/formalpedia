-- Prove2me | Theorems.hex_30.hex_9c.Thm_ProperEqExtensive_L55_ustar_system
-- name    : ProperEqExtensive.L55.ustar_system
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:06:55.029866+00:00
-- url     : https://prove2.me/theorems/309c4e1f-8a8b-5d86-9676-b0960ed3ba1c
-- title:
--   Lemma 5.5: the bottom-up LCP system computes $u^*[\sigma]$
-- statement:
--   This is the corrected bottom-up system for the values $u^*_i[\sigma]$ used in the LCP of Lemma 5.5 (extensive-form polymatrix games): every solution of the system computes $u^*$ exactly.
--
--   Let $(\Sigma,\mathcal J)$ be a tree-form decision problem with root sequence $\varnothing$. For a decision point $j$, let $A_j$ be its actions (child sequences $ja$), and for a sequence $\sigma'$ let $C_{\sigma'}$ be the decision points directly below it. Write $\tau\preceq\sigma$ when $\tau$ lies on the path from the root to $\sigma$. Let $u\in\mathbb R^\Sigma$ be a utility vector, and let
--   $$u^*[\sigma]=\sup\{\langle u,x\rangle : x\in X,\ x[\sigma]=1\}$$
--   be the best utility of a strategy playing to $\sigma$.
--
--   Suppose real tables $W_s[\sigma,\sigma']$ ($\sigma,\sigma'\in\Sigma$) and $W_d[\sigma,j]$ ($\sigma\in\Sigma$, $j\in\mathcal J$) satisfy, for all $\sigma$:
--   1. $W_s[\sigma,\sigma']=u[\sigma']+\sum_{j\in C_{\sigma'}}W_d[\sigma,j]$ for every $\sigma'$;
--   2. $W_d[\sigma,j]=W_s[\sigma,ja]$ whenever $ja\preceq\sigma$;
--   3. $W_d[\sigma,j]=\max_{a\in A_j}W_s[\sigma,ja]$ whenever no action of $j$ lies on the path to $\sigma$.
--
--   Then for every sequence $\sigma$,
--   $$W_s[\sigma,\varnothing]=u^*[\sigma].$$
--
--   This is the constraint system $u^*_i[\sigma,\sigma']=u_i[\sigma']+\sum_{j\in C_{\sigma'}}u^*_i[\sigma,j]$, $u^*_i[\sigma,j]=u^*_i[\sigma,ja]$ ($ja\preceq\sigma$), $u^*_i[\sigma,j]=\max_{a}u^*_i[\sigma,ja]$ ($j\not\preceq\sigma$) of the source, with the term $u_i[\sigma']$ that the printed version omits. It justifies the claim that the variable $u^*_i[\sigma,\varnothing]$ of the LCP represents $u^*_i[\sigma]$.
--
--   **Formalization Note** The maximum in condition 3 is stated as an upper bound attained by some action. `TFDP` is the platform's tree-form decision problem. `T.Anc τ σ` means $\tau\preceq\sigma$, and `T.ustar u σ` is the supremum above, taken over the sequence-form polytope `T.seqPoly`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), proof of Lemma 5.5 (LCP for extensive-form polymatrix games, constraints on u*_i[σ,·]), p. 15 (PDF p. 17); u*(σ) as in Section 4, p. 9.

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.L55

open ProperEqExtensive

theorem ustar_system (T : TFDP) (u : Fin T.m → ℝ) (Ws : Fin T.m → Fin T.m → ℝ)
    (Wd : Fin T.m → Fin T.k → ℝ)
    (h1 : ∀ σ σ', Ws σ σ' = u σ' + ∑ j ∈ Finset.univ.filter (fun j => T.parent j = σ'), Wd σ j)
    (h2 : ∀ σ j a, a ∈ T.acts j → T.Anc a σ → Wd σ j = Ws σ a)
    (h3 : ∀ σ j, (∀ a ∈ T.acts j, ¬ T.Anc a σ) →
      (∀ a ∈ T.acts j, Ws σ a ≤ Wd σ j) ∧ ∃ a ∈ T.acts j, Wd σ j = Ws σ a)
    (σ : Fin T.m) : Ws σ T.root = T.ustar u σ := by sorry

end ProperEqExtensive.L55
