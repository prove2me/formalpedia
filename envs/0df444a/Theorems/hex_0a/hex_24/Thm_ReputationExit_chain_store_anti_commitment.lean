-- Prove2me | Theorems.hex_0a.hex_24.Thm_ReputationExit_chain_store_anti_commitment
-- name    : ReputationExit.chain_store_anti_commitment
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:01:04.390704+00:00
-- url     : https://prove2.me/theorems/0a24b41c-35c0-5f0a-8379-8fe538ec702e
-- title:
--   Anti-commitment in the chain store: exit can be designed so that $V_*\ge M$ but $\limsup_{p\to1}\underline U\le\zeta$
-- statement:
--   The anti-commitment result of Proposition 3 applies to the chain-store payoffs: by choosing the exit technology, the Stackelberg payoff can be made arbitrarily large while the worst sequential equilibrium payoff stays arbitrarily small as reputational concerns vanish (Luo, *Reputation in the Shadow of Exit*, Proposition 3, pp. 12–13, applied to the chain-store game of Section 4, p. 18).
--
--   **Setting.** Keep the stage payoffs of Table 1 in Section 4, with $\delta\in(0,1)$, and the incumbent's action set $C=\{0,1\}$, where $0$ is Accommodate and $1$ is Fight. Only the survival function $f$ is redesigned. For a survival function $f'$, write $G'$ for the resulting stage game. Write $V_*$ for its lower Stackelberg payoff. For the commitment action $c^*$ and the prior $p=\mu_0(\omega_R)$ of the rational type, write $\underline U(p)$ and $\overline U(p)$ for the lowest and highest sequential equilibrium payoffs. There is no discounting.
--
--   **Statement.** For all $M>0$ and $\zeta>0$ there exist $\xi>0$, a survival function $f'$, and $c^*\in C$ such that:
--
--   1. $G'$ satisfies the standing assumption on survival with constant $\xi$ (that is, $f'$ is continuous with values in $(0,1-\xi]$), and Assumption 1;
--   2. $c^*$ is a lower Stackelberg action of $G'$, and $G'$ satisfies $c^*$-incentive compatibility;
--   3. for every $p\in(0,1)$, sequential equilibria exist and $V_*\le\overline U(p)$;
--   4. $V_*\ge M$;
--   5. for every $\zeta'>\zeta$ and all $p<1$ close enough to $1$, sequential equilibria exist and $\underline U(p)<\zeta'$; that is, $\limsup_{p\to1}\underline U(p)\le\zeta$.
--
--   The hypotheses of Proposition 3 hold for Table 1. Condition (1) holds because Accommodate is the incumbent's unique best stage action against either entrant action: $2>0$ and $2>2-\delta$. Condition (2) holds because the best reply to Accommodate (Enter) and the best reply to Fight (Stay Out) have disjoint supports. This is the remark on p. 13 that Condition (2) is satisfied by the example of Section 4. So even in the chain store, without the Markov refinement, reputation does not select a high payoff once exit is chosen adversarially.
--
--   **Formalization Note.** The redesigned game is `{ game δ ε η with f := f' }`, so the parameters $\varepsilon,\eta$ of Table 2 play no role. Proposition 3 is used in its finite-action form (`ReputationExit.proposition_3_finite`), which also requires the stage payoff of the separating action against its best replies to be positive; here that payoff is $v(\text{Out},\text{Fight})=2-\delta>0$.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Proposition 3 (Anti-Commitment), pp. 12-13, and the remark on p. 13 that Condition (2) holds in the examples of Sections 4 and 5; Section 4, p. 18 (Table 1)

import Definitions.hex_6a.hex_b2.Def_ReputationExit_ChainStore
set_option autoImplicit false

namespace ReputationExit

open ChainStore Filter Topology

/-- Luo, arXiv:2404.18884v8, Proposition 3 (Anti-Commitment), pp. 12-13, applied to the payoffs (u,v) of the chain-store game of Section 4 (Table 1, p. 18), using the remark on p. 13 that Condition (2) holds in the chain-store example: for every M, ζ > 0 there are ξ > 0, a survival function f' and a commitment action c* such that the game with Table 1 payoffs and survival f' satisfies the standing assumption with ξ and Assumption 1, c* is a Stackelberg action satisfying c*-IC, V_* ≥ M and V_* ≤ \bar U at every prior p ∈ (0,1), and yet limsup_{p → 1} \underline U ≤ ζ. -/
theorem chain_store_anti_commitment (δ ε η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ M ζ : ℝ, 0 < M → 0 < ζ →
      ∃ ξ : ℝ, 0 < ξ ∧ ∃ f' : (∀ _ : Fin 1, EntrantAction) → ℝ → ℝ,
        ∃ cstar : (game δ ε η).toEnv.C,
        let G' : StageGame 1 (fun _ => EntrantAction) Unit := { game δ ε η with f := f' }
        G'.StandingF ξ ∧ G'.Assumption1 ∧
        G'.toEnv.IsLowerStackelbergAction 1 cstar ∧ G'.toEnv.StrictIC 1 cstar ∧
        (∀ p ∈ Set.Ioo (0 : ℝ) 1, (G'.toEnv.seqPayoffs cstar 1 p).Nonempty ∧
          G'.toEnv.lowerStackelberg 1 ≤ G'.toEnv.upperSeq cstar 1 p) ∧
        M ≤ G'.toEnv.lowerStackelberg 1 ∧
        ∀ ζ' > ζ, ∀ᶠ p in 𝓝[<] (1 : ℝ),
          (G'.toEnv.seqPayoffs cstar 1 p).Nonempty ∧ G'.toEnv.lowerSeq cstar 1 p < ζ' := by sorry

end ReputationExit
