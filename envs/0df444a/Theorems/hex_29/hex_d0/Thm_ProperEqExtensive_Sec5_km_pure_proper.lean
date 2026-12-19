-- Prove2me | Theorems.hex_29.hex_d0.Thm_ProperEqExtensive_Sec5_km_pure_proper
-- name    : ProperEqExtensive.Sec5.km_pure_proper
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:22:56.26495+00:00
-- url     : https://prove2.me/theorems/29d0f16f-b071-5ac0-9a20-afc0be44762b
-- title:
--   KM local search yields pure proper equilibria in potential games
-- statement:
--   The symbolic local search over Kohlberg–Mertens (KM) rankings produces **pure** proper equilibria in finite potential games, the existence fact underlying Theorem 5.7(3).
--
--   Let $G$ be a finite normal-form game with nonempty pure-strategy sets $S_j$ and an exact potential $\Phi$. For a ranking profile $r$ (bijections $r_j:S_j\to\{0,\dots,|S_j|-1\}$) and $0<\epsilon<1$, let $\pi^r(\epsilon)$ be the geometric KM perturbation $\pi^r_j(\epsilon)(a)\propto\epsilon^{r_j(a)}$, and $\bar\Phi_\epsilon(r)$ the expected potential under $\pi^r(\epsilon)$.
--
--   **Claim.**
--
--   1. Let $\epsilon_t\to0$ with $0<\epsilon_t<1$, and suppose $r$ is a local maximum of $\bar\Phi_{\epsilon_t}$ under unilateral ranking changes for every $t$. Then the pure profile $s^*$, where each player plays her top-ranked strategy $s^*_j=r_j^{-1}(0)$, is a proper equilibrium of $G$.
--   2. Such $r$ and $(\epsilon_t)$ exist.
--
--   In particular, every finite potential game has a pure proper equilibrium. Moreover, a ranking profile that is locally optimal for all small $\epsilon$ directly exhibits one, which is the form of solution sought by PLS-style symbolic local search. This gives a new proof, via potential local search, of the existence result [pure_proper_of_potential](p2m:theorem/ef5cdb2a-3d8a-54ed-bdef-5f3a0886d1f0).
--
--   **Formalization Note** Proper equilibrium is the platform's `NFGame.IsProperEq` (Definition 2.4): a limit of $\epsilon_t$-proper equilibria with $\epsilon_t\to0^+$.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Theorem 5.7(3) and its proof (PDF p. 17-18), via the framework of Anagnostides et al. (2025); Definition 2.4.

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game

namespace ProperEqExtensive.Sec5

open ProperEqExtensive Classical

theorem km_pure_proper {ι : Type} [Fintype ι] {S : ι → Type} [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]
    (G : NFGame ι S) (Φ : (∀ i, S i) → ℝ)
    (hpot : ∀ i s a, G.u i (Function.update s i a) - G.u i s = Φ (Function.update s i a) - Φ s) :
    (∀ (r : ∀ i, S i ≃ Fin (Fintype.card (S i))) (εt : ℕ → ℝ),
      (∀ t, 0 < εt t ∧ εt t < 1) → Filter.Tendsto εt Filter.atTop (nhds 0) →
      (∀ t i (r' : S i ≃ Fin (Fintype.card (S i))),
        ∑ s, (∏ j, (fun j (a : S j) => εt t ^ (Function.update r i r' j a : ℕ) /
            ∑ k : Fin (Fintype.card (S j)), εt t ^ (k : ℕ)) j (s j)) * Φ s ≤
        ∑ s, (∏ j, (fun j (a : S j) => εt t ^ (r j a : ℕ) /
            ∑ k : Fin (Fintype.card (S j)), εt t ^ (k : ℕ)) j (s j)) * Φ s) →
      G.IsProperEq (fun j => pureMixed ((r j).symm ⟨0, Fintype.card_pos⟩))) ∧
    ∃ (r : ∀ i, S i ≃ Fin (Fintype.card (S i))) (εt : ℕ → ℝ),
      (∀ t, 0 < εt t ∧ εt t < 1) ∧ Filter.Tendsto εt Filter.atTop (nhds 0) ∧
      ∀ t i (r' : S i ≃ Fin (Fintype.card (S i))),
        ∑ s, (∏ j, (fun j (a : S j) => εt t ^ (Function.update r i r' j a : ℕ) /
            ∑ k : Fin (Fintype.card (S j)), εt t ^ (k : ℕ)) j (s j)) * Φ s ≤
        ∑ s, (∏ j, (fun j (a : S j) => εt t ^ (r j a : ℕ) /
            ∑ k : Fin (Fintype.card (S j)), εt t ^ (k : ℕ)) j (s j)) * Φ s := by sorry

end ProperEqExtensive.Sec5
