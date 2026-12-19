-- Prove2me | Theorems.hex_04.hex_ff.Thm_DelegUnique_condition_4_1_criterion
-- name    : DelegUnique.condition_4_1_criterion
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:57:29.652823+00:00
-- url     : https://prove2.me/theorems/04ff7970-b650-5a5d-b8df-422e3e21be9d
-- title:
--   Section 4, p. 17, (4.1) — strategic equivalence to an enforcement game with self-enforcing profile a* iff Φ < 0 off a* for some weights
-- statement:
--   For every finite game $G$ and every profile $a^*$: $G$ is strategically equivalent to an enforcement game with self-enforcing profile $a^*$ if and only if there are weights $\gamma_i > 0$ such that $\Phi(a) = \sum_i \gamma_i(u_i(a_i, a_{-i}) - u_i(a^*_i, a_{-i})) < 0$ for every $a \ne a^*$. Standing assumption of the paper (p. 7): every player has at least two actions, $|A_i| \ge 2$.
--
--   Differences from the source:
--   - encoding: players N = {1, …, n}, finite action sets A_i, utilities u_i : A → ℝ → any finite type ι of players, finite types A i, u : ι → (∀ i, A i) → ℝ; (a'_i, a_{-i}) is Function.update a i a'_i; reason: labelling only; an empty player set gives only trivial instances
--   - encoding: β_i : A_{-i} → ℝ → β i a function of (j : {j // j ≠ i}) → A j; reason: A_{-i} = ∏_{j≠i} A_j literally
--   - reading: 'G is strategically equivalent to an enforcement game iff (4.1) holds for some weights γ_i > 0 and all a ≠ a*' (a* implicit) → for each fixed a*: equivalent to an enforcement game whose self-enforcing profile is a* iff (4.1) at a*; reason: the derivation on p. 17 fixes a*; the printed form follows by quantifying a* existentially on both sides
-- source:
--   Fedor Sandomirskiy and Ben Wincelberg, Delegation in Strategic Environments and Equilibrium Uniqueness, arXiv:2602.21470v1, Section 4, p. 17, (4.1)

import Mathlib
import Definitions.hex_39.hex_1b.Def_DelegUnique_CCE
import Definitions.hex_b6.hex_34.Def_DelegUnique_IsEnforcementGame

namespace DelegUnique

/-- **Condition (4.1) criterion** (arXiv:2602.21470v1, Section 4, p. 17, (4.1)). For every profile
`a*`, `G` is strategically equivalent to an enforcement game with self-enforcing profile `a*` if
and only if there are weights `γ_i > 0` with
`Φ(a) = ∑_i γ_i (u_i(a_i, a_{-i}) − u_i(a*_i, a_{-i})) < 0` for every `a ≠ a*`. -/
theorem condition_4_1_criterion {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (hA : ∀ i, 2 ≤ Fintype.card (A i))
    (u : ι → (∀ i, A i) → ℝ) (aStar : ∀ i, A i) :
    (∃ v : ι → (∀ i, A i) → ℝ, IsEnforcementGame v aStar ∧ StratEquiv u v) ↔
      ∃ γ : ι → ℝ, (∀ i, 0 < γ i) ∧ ∀ a, a ≠ aStar → localPotential u γ aStar a < 0 := by sorry

end DelegUnique
