-- Prove2me | Theorems.hex_02.hex_56.Thm_ProperEqExtensive_Sec5_km_symbolic_proper
-- name    : ProperEqExtensive.Sec5.km_symbolic_proper
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:26:05.536076+00:00
-- url     : https://prove2.me/theorems/02560ca7-5adf-565c-bfa9-7121984cbca0
-- title:
--   Symbolic KM $\epsilon$-proper equilibria in potential games
-- statement:
--   Finite potential games admit a **symbolic** $\epsilon$-proper equilibrium given by a single Kohlberg–Mertens (KM) ranking profile. One combinatorial object, a ranking of every player's strategies, defines an $\epsilon$-proper equilibrium simultaneously for all sufficiently small $\epsilon>0$.
--
--   Let $G$ be a finite normal-form game with nonempty pure-strategy sets $S_j$ and an exact potential $\Phi$. A ranking profile $r$ assigns to each player $j$ a bijection $r_j:S_j\to\{0,\dots,|S_j|-1\}$ and induces the geometric perturbation
--
--   $$
--   \pi^r_j(\epsilon)(a)=\frac{\epsilon^{r_j(a)}}{\sum_{k<|S_j|}\epsilon^k}.
--   $$
--
--   **Claim.** There are a ranking profile $r$ and $\epsilon_0>0$ such that $\pi^r(\epsilon)$ is an $\epsilon$-proper equilibrium of $G$ for every $0<\epsilon<\epsilon_0$.
--
--   This is the solution concept of symbolic local search for proper equilibria in potential games, the framework invoked for Theorem 5.7(3): local search over ranking profiles, comparing expected potentials as polynomials in $\epsilon$ near $0^+$. As $\epsilon\to0$, $\pi^r(\epsilon)$ converges to the pure profile of top-ranked strategies, which is therefore a pure proper equilibrium.
--
--   **Formalization Note** The $\epsilon$-proper equilibrium is the platform's `NFGame.IsEpsProperEq` (Definition 2.4).
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Theorem 5.7(3) and its proof (PDF p. 17-18), via the framework of Anagnostides et al. (2025); Definition 2.4.

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game

namespace ProperEqExtensive.Sec5

open ProperEqExtensive Classical

theorem km_symbolic_proper {ι : Type} [Fintype ι] {S : ι → Type} [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]
    (G : NFGame ι S) (Φ : (∀ i, S i) → ℝ)
    (hpot : ∀ i s a, G.u i (Function.update s i a) - G.u i s = Φ (Function.update s i a) - Φ s) :
    ∃ (r : ∀ i, S i ≃ Fin (Fintype.card (S i))) (ε₀ : ℝ), 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      G.IsEpsProperEq ε (fun j (a : S j) => ε ^ (r j a : ℕ) / ∑ k : Fin (Fintype.card (S j)), ε ^ (k : ℕ)) := by sorry

end ProperEqExtensive.Sec5
