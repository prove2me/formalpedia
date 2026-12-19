-- Prove2me | Theorems.hex_3f.hex_90.Thm_ProperEqExtensive_Sec5_km_local_max_proper
-- name    : ProperEqExtensive.Sec5.km_local_max_proper
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:19:35.746398+00:00
-- url     : https://prove2.me/theorems/3f90af49-15c2-5f39-855f-945158e5f620
-- title:
--   Local maxima of the KM-perturbed potential are $\epsilon$-proper equilibria
-- statement:
--   In a finite potential game, local maxima of the expected potential over geometric Kohlberg–Mertens (KM) perturbations are exactly the targets of the local search behind Theorem 5.7(3). They are $\epsilon$-proper equilibria, and they always exist.
--
--   Let $G$ be a finite normal-form game with nonempty pure-strategy sets $S_j$ and an exact potential $\Phi$, and fix $0<\epsilon<1$. A *ranking profile* $r$ assigns to every player $j$ a bijection $r_j:S_j\to\{0,\dots,|S_j|-1\}$. It induces the mixed profile
--
--   $$
--   \pi^r_j(a)=\frac{\epsilon^{r_j(a)}}{\sum_{k<|S_j|}\epsilon^k}
--   $$
--
--   and the expected potential $\bar\Phi(r)=\sum_s\bigl(\prod_j\pi^r_j(s_j)\bigr)\Phi(s)$.
--
--   **Claim.**
--
--   1. If $r$ is a local maximum of $\bar\Phi$ under unilateral ranking changes, i.e. $\bar\Phi(r_{-i},r_i')\le\bar\Phi(r)$ for every player $i$ and ranking $r_i'$, then $\pi^r$ is an $\epsilon$-proper equilibrium of $G$.
--   2. Such a local maximum exists.
--
--   This is the local-search structure behind PLS membership. The search space is the finite set of ranking profiles, the objective is the expected potential, and a neighbor changes one player's ranking. Every local optimum is an $\epsilon$-proper equilibrium, with no tie-breaking assumptions on utilities.
--
--   **Formalization Note** Ranking profiles are dependent functions of bijections onto `Fin |S_j|`. The $\epsilon$-proper equilibrium is the platform's `NFGame.IsEpsProperEq` (Definition 2.4).
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Theorem 5.7(3) and its proof (PDF p. 17-18), via the framework of Anagnostides et al. (2025); Definition 2.4.

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game

namespace ProperEqExtensive.Sec5

open ProperEqExtensive Classical

theorem km_local_max_proper {ι : Type} [Fintype ι] {S : ι → Type} [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]
    (G : NFGame ι S) (Φ : (∀ i, S i) → ℝ)
    (hpot : ∀ i s a, G.u i (Function.update s i a) - G.u i s = Φ (Function.update s i a) - Φ s)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    (∀ r : ∀ i, S i ≃ Fin (Fintype.card (S i)),
      (∀ i (r' : S i ≃ Fin (Fintype.card (S i))),
        ∑ s, (∏ j, (fun j (a : S j) => ε ^ (Function.update r i r' j a : ℕ) /
            ∑ k : Fin (Fintype.card (S j)), ε ^ (k : ℕ)) j (s j)) * Φ s ≤
        ∑ s, (∏ j, (fun j (a : S j) => ε ^ (r j a : ℕ) /
            ∑ k : Fin (Fintype.card (S j)), ε ^ (k : ℕ)) j (s j)) * Φ s) →
      G.IsEpsProperEq ε (fun j (a : S j) => ε ^ (r j a : ℕ) /
            ∑ k : Fin (Fintype.card (S j)), ε ^ (k : ℕ))) ∧
    ∃ r : ∀ i, S i ≃ Fin (Fintype.card (S i)),
      ∀ i (r' : S i ≃ Fin (Fintype.card (S i))),
        ∑ s, (∏ j, (fun j (a : S j) => ε ^ (Function.update r i r' j a : ℕ) /
            ∑ k : Fin (Fintype.card (S j)), ε ^ (k : ℕ)) j (s j)) * Φ s ≤
        ∑ s, (∏ j, (fun j (a : S j) => ε ^ (r j a : ℕ) /
            ∑ k : Fin (Fintype.card (S j)), ε ^ (k : ℕ)) j (s j)) * Φ s := by sorry

end ProperEqExtensive.Sec5
