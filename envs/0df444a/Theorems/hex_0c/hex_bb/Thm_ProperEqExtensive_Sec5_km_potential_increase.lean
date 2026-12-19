-- Prove2me | Theorems.hex_0c.hex_bb.Thm_ProperEqExtensive_Sec5_km_potential_increase
-- name    : ProperEqExtensive.Sec5.km_potential_increase
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:04:16.522223+00:00
-- url     : https://prove2.me/theorems/0cbb0081-14a2-587d-a69d-c604b9f89b46
-- title:
--   KM proper switches increase the potential
-- statement:
--   In a potential game, switching one player to a Kohlberg–Mertens (KM) proper best response, built from geometric $\epsilon$-weights, increases the expected potential. This is the monotonicity step of the local-search (PLS) argument behind Theorem 5.7(3).
--
--   Let $G$ be a finite normal-form game with players $\iota$, nonempty pure-strategy sets $S_j$, and utilities $u_j$. Let $\Phi$ be an exact potential: $u_i(a,s_{-i})-u_i(s)=\Phi(a,s_{-i})-\Phi(s)$ for every player $i$, profile $s$, and deviation $a$. Fix a mixed profile $\pi$, a player $i$ with $m=|S_i|$ strategies, and $0<\epsilon<1$. For a ranking (bijection) $r:S_i\to\{0,\dots,m-1\}$, let
--
--   $$
--   p_r(a)=\frac{\epsilon^{r(a)}}{\sum_{k<m}\epsilon^k}
--   $$
--
--   be the geometric perturbation it induces. Write $\bar\Phi(\sigma)=\sum_s\bigl(\prod_j\sigma_j(s_j)\bigr)\Phi(s)$ for the expected potential.
--
--   **Claim.** Let the ranking $\rho$ be consistent with player $i$'s deviation utilities against $\pi$, i.e. $u_i(b,\pi_{-i})<u_i(a,\pi_{-i})\Rightarrow\rho(a)<\rho(b)$. Then:
--
--   1. replacing $\pi_i$ by $p_\rho$ gives an $\epsilon$-proper best response of player $i$;
--   2. for every ranking $\rho'$, $\bar\Phi(p_{\rho'},\pi_{-i})\le\bar\Phi(p_\rho,\pi_{-i})$; and
--   3. the inequality in (2) is strict if $\rho'$ ranks some strictly better strategy behind a strictly worse one.
--
--   Hence symbolic better-response dynamics over geometric KM perturbations strictly increases the potential until every player's ranking is consistent with its utilities. A local maximum is then an $\epsilon$-proper equilibrium.
--
--   **Formalization Note** Strategies are compared through `devUtil`, the expected utility of a pure deviation against $\pi_{-i}$. The theorem does not assume that $\pi_{-i}$ consists of probability vectors.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Theorem 5.7(3) and its proof (PDF p. 17-18), via the framework of Anagnostides et al. (2025); Definition 2.4 (proper best response).

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game

namespace ProperEqExtensive.Sec5

open ProperEqExtensive Classical

theorem km_potential_increase {ι : Type} [Fintype ι] {S : ι → Type} [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]
    (G : NFGame ι S) (Φ : (∀ i, S i) → ℝ)
    (hpot : ∀ i s a, G.u i (Function.update s i a) - G.u i s = Φ (Function.update s i a) - Φ s)
    (π : ∀ i, S i → ℝ) (i : ι) (ρ ρ' : S i ≃ Fin (Fintype.card (S i))) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hρ : ∀ a b, G.devUtil i b π < G.devUtil i a π → ρ a < ρ b) :
    G.IsEpsProperBR ε i (Function.update π i
        (fun a => ε ^ (ρ a : ℕ) / ∑ k : Fin (Fintype.card (S i)), ε ^ (k : ℕ))) ∧
    (∑ s, (∏ j, Function.update π i
        (fun a => ε ^ (ρ' a : ℕ) / ∑ k : Fin (Fintype.card (S i)), ε ^ (k : ℕ)) j (s j)) * Φ s ≤
      ∑ s, (∏ j, Function.update π i
        (fun a => ε ^ (ρ a : ℕ) / ∑ k : Fin (Fintype.card (S i)), ε ^ (k : ℕ)) j (s j)) * Φ s) ∧
    ((∃ a b, G.devUtil i b π < G.devUtil i a π ∧ ρ' b < ρ' a) →
      ∑ s, (∏ j, Function.update π i
        (fun a => ε ^ (ρ' a : ℕ) / ∑ k : Fin (Fintype.card (S i)), ε ^ (k : ℕ)) j (s j)) * Φ s <
      ∑ s, (∏ j, Function.update π i
        (fun a => ε ^ (ρ a : ℕ) / ∑ k : Fin (Fintype.card (S i)), ε ^ (k : ℕ)) j (s j)) * Φ s) := by sorry

end ProperEqExtensive.Sec5
