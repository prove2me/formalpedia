-- Prove2me | Theorems.hex_2c.hex_5e.Thm_DelegUnique_proposition_4_1
-- name    : DelegUnique.proposition_4_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:58:29.043799+00:00
-- url     : https://prove2.me/theorems/2c5e5a96-ede7-53a9-b00b-1da5889bd85c
-- title:
--   Proposition 4.1 — in a two-player contest a strict pure Nash equilibrium is the unique CCE
-- statement:
--   Consider a two-player contest (4.6) with efforts in $(0, \infty)$, success functions with $p_1(a) + p_2(a) = 1$ for all $a$, prize values $v_i > 0$ and arbitrary effort costs $c_i$, so $u_i(a) = v_i p_i(a) - c_i(a_i)$. If $a^*$ is a strict pure Nash equilibrium, then $\delta_{a^*}$ is the unique CCE: a CCE is a probability measure on $(0,\infty)^2$ under which the expected utilities (of play and of every fixed-effort deviation) are well defined and no fixed effort is a profitable deviation. No sign, monotonicity, boundedness or measurability condition is imposed on $p_i$ or $c_i$.
--
--   Differences from the source:
--   - encoding: players 1, 2 → Fin 2 = {0, 1}; reason: labelling only
--   - encoding: efforts a_i > 0 → the subtype Effort = Set.Ioi 0 with the Borel σ-algebra of ℝ restricted to it; profiles with the product σ-algebra; reason: the same measurable space (0, ∞)²
--   - reading: CCE of a contest with possibly unbounded utilities → probability measures μ with u_i and every a ↦ u_i(a'_i, a_{-i}) μ-integrable, plus the CCE inequalities; reason: p. 20: boundedness 'is only used to ensure that expected utilities with respect to µ are well defined'; integrability is exactly that requirement
--   - encoding: 'a* is the unique CCE' → measCCE u = {Measure.dirac a*}; reason: 'unique' means a singleton set
-- source:
--   Fedor Sandomirskiy and Ben Wincelberg, Delegation in Strategic Environments and Equilibrium Uniqueness, arXiv:2602.21470v1, Proposition 4.1, p. 21

import Mathlib
import Definitions.hex_6b.hex_d1.Def_DelegUnique_measCCE
import Definitions.hex_b6.hex_34.Def_DelegUnique_IsEnforcementGame
import Definitions.hex_c5.hex_81.Def_DelegUnique_contestUtility
open MeasureTheory

namespace DelegUnique

/-- **Proposition 4.1** (arXiv:2602.21470v1, p. 21). In a two-player contest (4.6) with
`p_1 + p_2 = 1` and prize values `v_i > 0`, if the effort profile `a*` is a strict pure Nash
equilibrium then `δ_{a*}` is the unique CCE: the CCE are the probability measures on `(0, ∞)²`
under which the expected utilities are well defined and no fixed effort is a profitable deviation,
and the only one is `δ_{a*}`. No sign, monotonicity or measurability condition is imposed on
`p_i` or `c_i`. -/
theorem proposition_4_1 (p : Fin 2 → (Fin 2 → Effort) → ℝ) (v : Fin 2 → ℝ)
    (c : Fin 2 → Effort → ℝ) (hp : ∀ a, p 0 a + p 1 a = 1) (hv : ∀ i, 0 < v i)
    (aStar : Fin 2 → Effort) (hNE : IsStrictNE (contestUtility p v c) aStar) :
    measCCE (contestUtility p v c) = {Measure.dirac aStar} := by sorry

end DelegUnique
