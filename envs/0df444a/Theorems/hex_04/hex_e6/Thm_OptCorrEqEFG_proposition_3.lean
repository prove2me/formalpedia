-- Prove2me | Theorems.hex_04.hex_e6.Thm_OptCorrEqEFG_proposition_3
-- name    : OptCorrEqEFG.proposition_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:47:48.379642+00:00
-- url     : https://prove2.me/theorems/04e6b904-ff85-56a2-b309-5237230cfcfd
-- title:
--   Proposition 3 — in G_Φ a pure profile has expected objective 1 iff it is the good profile of a valid pair, otherwise < 1
-- statement:
--   Let $\Phi$ have $n\ge1$ variables and let $\sigma$ be a pure strategy profile of $G_\Phi$. If $\sigma$ is the good strategy profile $\sigma^p$ of a valid pair $p$, then the expectation under $\sigma$ of the objective function is $1$; otherwise it is strictly less than $1$.
--
--   Differences from the source:
--   - reading: arbitrary objective value per leaf (outcomes 0 and 1 differ only in the objective) → an extra objective player with no decision node whose payoff is the objective value; ω = that payoff; reason: footnote 3 (p. 10) adapts the reduction this way so that ω is linear in the payoffs, as the Threshold problem requires
--   - encoding: Φ over x_1, …, x_n → hypothesis 1 ≤ n; reason: for n = 0 the chance root of G_Φ has no successor and no distribution, so G_Φ is undefined
--   - encoding: players η, f, ∀_j, information sets A_i, C, _jK_i, D_j, literals as actions → players 0, 1, 3 + rank(j), information sets and actions numbered (x̄ = 0, x = 1, ✓ = 2); reason: Lean convention; renaming changes no instance
-- source:
--   Cheval, Horn, Paul and Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, arXiv:2507.11509v2, Proposition 3, p. 30

import Mathlib
import Definitions.hex_df.hex_fb.Def_OptCorrEqEFG_QBFGame

set_option autoImplicit false

namespace OptCorrEqEFG

/-- **Proposition 3** (Cheval, Horn, Paul and Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, arXiv:2507.11509v2, Proposition 3, p. 30). Let `σ` be a strategy profile. If `σ` is the
good strategy profile of a valid pair, then the expectation under `σ` of the objective function is
`1`; otherwise, it is strictly less than `1`.

**Formalization Note.** `σ` is a pure profile of `G_Φ`; its expectation of the objective is
`E_{δ_σ}(ω)` for the Dirac plan `δ_σ` and the objective `objΦ` (the objective player's payoff,
footnote 3). `G_Φ` needs `n ≥ 1`: with no variable its chance root has no successor and no
distribution, so the game is undefined. -/
theorem proposition_3 (Φ : DNFQBF) (hn : 1 ≤ Φ.n) (σ : Φ.game.Prof) :
    ((∃ p, Φ.ValidPair p ∧ Φ.IsGoodProfile p σ) →
        Φ.game.expObj (Φ.game.dirac σ) Φ.objΦ = 1) ∧
    ((¬ ∃ p, Φ.ValidPair p ∧ Φ.IsGoodProfile p σ) →
        Φ.game.expObj (Φ.game.dirac σ) Φ.objΦ < 1) := by sorry

end OptCorrEqEFG
