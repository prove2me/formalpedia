-- Prove2me | Theorems.hex_28.hex_36.Thm_ProperEqExtensive_Sec5_efg_planMixture_local_search
-- name    : ProperEqExtensive.Sec5.efg_planMixture_local_search
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:07:24.20541+00:00
-- url     : https://prove2.me/theorems/28361c71-0077-5ece-a78c-a67e3becde32
-- title:
--   Plan-mixture local search yields proper equilibria of potential EFGs
-- statement:
--   **Symbolic local search over sequence-form plan mixtures** finds proper equilibria of potential extensive-form games. This is the mathematical content behind Theorem 5.7(3): Lemma 5.4's sequential proper best responses, combined with the potential-game local search framework of Anagnostides et al.
--
--   Let $\Gamma$ be an extensive-form game whose normal form (on pure sequence-form plans) is an exact potential game. Player $i$ has sequence set $\Sigma_i$, $|\Sigma_i|=d_i$. A plan-mixture strategy of player $i$ consists of
--
--   - a ranking $\pi_i:\Sigma_i\to\{0,\dots,d_i-1\}$ (a bijection), and
--   - for every sequence $\sigma$, a pure plan $b_{i,\sigma}$ that plays to $\sigma$.
--
--   For $\eta>0$ it induces the sequence-form strategy
--
--   $$
--   x_i(\eta)=\frac{\sum_{\sigma\in\Sigma_i}\eta^{\pi_i(\sigma)}\,b_{i,\sigma}}{\sum_{\sigma\in\Sigma_i}\eta^{\pi_i(\sigma)}} .
--   $$
--
--   **Claim.** There are rankings $\pi_i$ and plans $b_{i,\sigma}$ (one per player and sequence) such that
--
--   1. for some $\eta_0>0$ and every $0<\eta<\eta_0$, the profile $x(\eta)$ is a $2\eta$-sequentially proper equilibrium of $\Gamma$;
--   2. the pure profile $x(0)$, in which each player plays the plan $b_{i,\sigma}$ of its top-ranked sequence $\pi_i(\sigma)=0$, is a normal-form proper equilibrium of $\Gamma$.
--
--   The profile is a local optimum of the potential over plan-mixture profiles, with potentials compared as polynomials in $\eta$ as $\eta\to0^+$. Each player has finitely many plan-mixture strategies, and each strategy is described by $O(d_i)$ plans. So the result is a symbolic local search problem over polynomial-size states, as required for PLS membership. It also gives a new proof that potential extensive-form games have pure normal-form proper equilibria.
--
--   **Formalization Note** $\epsilon$-sequentially proper equilibria are `EFG.IsEpsSeqProperEq` (fully mixed form, p. 10). Normal-form proper equilibria are `EFG.IsNFProperEqPoint`. The potential is `EFG.IsPotential`, on pure plan profiles.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Theorem 5.7(3) and its proof (PDF p. 17-18: '(3) from Lemma 5.4, and the framework of Anagnostides et al. [2025]'), Section 4 (sequentially proper best responses, Theorem 4.2); Anagnostides et al., arXiv:2511.03968, Theorems B.2/B.6.

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.Sec5

open ProperEqExtensive

theorem efg_planMixture_local_search (Γ : EFG) (hΓ : Γ.IsPotential) :
    ∃ (π : ∀ i, Fin (Γ.T i).m ≃ Fin (Γ.T i).m) (b : ∀ i, Fin (Γ.T i).m → Fin (Γ.T i).m → ℝ),
      (∀ i σ, b i σ ∈ (Γ.T i).pureThrough σ) ∧
      (∃ η0 : ℝ, 0 < η0 ∧ ∀ η : ℝ, 0 < η → η < η0 →
        Γ.IsEpsSeqProperEq (2 * η)
          (fun i τ => (∑ σ, η ^ (π i σ : ℕ) * b i σ τ) / ∑ σ, η ^ (π i σ : ℕ))) ∧
      Γ.IsNFProperEqPoint (fun i => b i ((π i).symm ⟨0, Fin.pos (Γ.T i).root⟩)) := by sorry

end ProperEqExtensive.Sec5
