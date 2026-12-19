-- Prove2me | Theorems.hex_12.hex_5e.Thm_ProperEqExtensive_Sec5_symbolic_planMixture_BR
-- name    : ProperEqExtensive.Sec5.symbolic_planMixture_BR
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:13:40.018245+00:00
-- url     : https://prove2.me/theorems/125e0e0c-2913-516b-a755-a39076bbe2df
-- title:
--   Symbolic plan-mixture best responses
-- statement:
--   **Symbolic sequentially proper best responses exist as plan mixtures**: against a utility vector that depends polynomially on a symbolic $\eta$, a single choice of plans and ranking is optimal and $u^*$-consistent for every sufficiently small $\eta>0$.
--
--   Let $T$ be a tree-form decision problem with sequence set $\Sigma$, $|\Sigma|=d$, and let $u(\eta)\in\mathbb R[\eta]^{\Sigma}$ be a vector of real polynomials. Write $u^*_\eta(\sigma)$ for the value of LP (3) for the utility vector $u(\eta)$. **Claim.** There are
--
--   - a pure plan $b_\sigma$ playing to $\sigma$, for each $\sigma\in\Sigma$,
--   - a ranking $\pi:\Sigma\to\{0,\dots,d-1\}$ (a bijection), and
--   - a threshold $\eta_0>0$,
--
--   such that for every $0<\eta<\eta_0$:
--
--   1. every $b_\sigma$ is optimal, $\langle u(\eta),b_\sigma\rangle=u^*_\eta(\sigma)$;
--   2. $\pi$ is $u^*_\eta$-consistent: $u^*_\eta(\sigma)<u^*_\eta(\sigma')\Rightarrow\pi(\sigma')<\pi(\sigma)$.
--
--   By the plan-mixture best-response lemma, the plan mixture $\sum_\sigma\eta^{\pi(\sigma)}b_\sigma/\sum_\sigma\eta^{\pi(\sigma)}$ is then a $2\eta$-sequentially proper best response to $u(\eta)$ for all small $\eta$, *with fixed combinatorial data*. In the local search behind Theorem 5.7(3), a player's utility vector against the opponents' symbolic strategies is such a polynomial vector. This lemma says the neighbour function is well defined: it moves a player to one plan-mixture vertex that is a symbolic $\epsilon$-sequentially proper best response.
--
--   **Formalization Note** Polynomials are `Polynomial ℝ`, evaluated at $\eta$. $u^*$ is `TFDP.ustar`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 4 (LP (3), sequentially proper best responses, p. 9-10) and proof of Theorem 5.7(3) (PDF p. 18), symbolic best responses as in Anagnostides et al., arXiv:2511.03968, Theorem B.6.

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.Sec5

open ProperEqExtensive

theorem symbolic_planMixture_BR (T : TFDP) (u : Fin T.m → Polynomial ℝ) :
    ∃ (π : Fin T.m ≃ Fin T.m) (b : Fin T.m → Fin T.m → ℝ) (η0 : ℝ), 0 < η0 ∧
      (∀ σ, b σ ∈ T.pureThrough σ) ∧
      ∀ η : ℝ, 0 < η → η < η0 →
        (∀ σ, ip (fun τ => (u τ).eval η) (b σ) = T.ustar (fun τ => (u τ).eval η) σ) ∧
        ∀ σ σ', T.ustar (fun τ => (u τ).eval η) σ < T.ustar (fun τ => (u τ).eval η) σ' →
          π σ' < π σ := by sorry

end ProperEqExtensive.Sec5
