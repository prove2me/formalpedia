-- Prove2me | Theorems.hex_38.hex_ff.Thm_OptCorrEqEFG_proposition_13
-- name    : OptCorrEqEFG.proposition_13
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:54:36.826835+00:00
-- url     : https://prove2.me/theorems/38ffb2e7-e0d0-5b4c-ba8f-9c6d158c2c4e
-- title:
--   Proposition 13 — every fixed point of f is a Nash equilibrium
-- statement:
--   Let $G$ be an extensive-form game with perfect recall and $\tau$ a behavioral strategy profile with $f(\tau)=\tau$. Then $\tau$ is a Nash equilibrium: no player gains by switching to another behavioral strategy.
--
--   Differences from the source:
--   - encoding: τ: 𝓘 → Δ(𝓐) with τ(I)(a) > 0 ⇒ a ∈ A(I) → values of τ on A(I) only; reason: the values off A(I) are 0 in the source
--   - encoding: players 1..n, abstract information sets and action sets → players Fin n, information sets and actions numbered 0, 1, …, the tree on a finite node type with labelled parent edges; reason: Lean convention; every finite game has such a description and renaming changes no instance
-- source:
--   Cheval, Horn, Paul and Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, arXiv:2507.11509v2, Proposition 13, p. 55

import Mathlib
import Definitions.hex_89.hex_18.Def_OptCorrEqEFG_Behavioral

set_option autoImplicit false

namespace OptCorrEqEFG

open EFG

/-- **Proposition 13** (Cheval, Horn, Paul and Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, arXiv:2507.11509v2, Proposition 13, p. 55). Let `τ` be a fixed point of `f`. Then `τ`
is a Nash equilibrium.

**Formalization Note.** `τ` is a behavioral strategy profile with `fMap τ = τ`; Nash equilibrium
is against every behavioral deviation of every player (p. 50). -/
theorem proposition_13 {V : Type} [Fintype V] [DecidableEq V] (G : EFG V) (hG : G.WellFormed)
    (hPR : G.PerfectRecall) (τ : G.BProf) (hτ : G.IsBehavioral τ) (hfix : G.fMap τ = τ) :
    G.IsNash τ := by sorry

end OptCorrEqEFG
