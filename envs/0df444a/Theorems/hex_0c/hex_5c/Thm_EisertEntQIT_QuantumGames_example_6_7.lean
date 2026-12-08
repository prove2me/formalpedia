-- Prove2me | Theorems.hex_0c.hex_5c.Thm_EisertEntQIT_QuantumGames_example_6_7
-- name    : EisertEntQIT.QuantumGames.example_6_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:09:38.90028+00:00
-- url     : https://prove2.me/theorems/0c5ced8f-55fd-57fc-8f98-a20b0028856d
-- title:
--   Example 6.7 — Chicken with $S^{(6.2)}$: $(Q,Q)$ is a Pareto-optimal Nash equilibrium paying 6 (corrected: $(U(\pi/2,0),U(\pi/2,0))$ is a second one; $(Q,Q)$ is the unique Pareto-optimal one)
-- statement:
--   Quantum Chicken game (pay-offs of Fig. 6.8) with initial state $\psi_{CC}$, both players restricted to $S^{(6.2)}$.
--
--   1. $(C,D)$ and $(D,C)$ are not Nash equilibria; $P_B(D,Q)=8$ and $P_B(D,C)=2$.
--   2. $(Q,Q)$ is a Nash equilibrium with $P_A(Q,Q)=P_B(Q,Q)=6$, and it is Pareto optimal.
--   3. $(U(\pi/2,0),U(\pi/2,0))$ is also a Nash equilibrium, with $P_A=P_B=4$, and it is not Pareto optimal.
--   4. Every Nash equilibrium $(\mathcal E_A,\mathcal E_B)$ satisfies $\mathcal E_A\sim Q$ and $\mathcal E_B\sim Q$, or $\mathcal E_A\sim U(\pi/2,0)$ and $\mathcal E_B\sim U(\pi/2,0)$ (equivalence (6.4)).
--   5. Hence every Pareto-optimal Nash equilibrium has $\mathcal E_A\sim Q$ and $\mathcal E_B\sim Q$.
--
--   Differences from the source:
--   - encoding: a quantum strategy E ≃ U, measurement projectors π_xy built from the vectors (6.12)-(6.15) → the strategy is its 2×2 matrix U; π_xy = |ψ_xy⟩⟨ψ_xy| with ψ_xy = (X_x ⊗ X_y)ψ_CC, X_C = C, X_D = D; reason: the pay-offs depend only on (U ⊗ V)ρ(U ⊗ V)†, and (X_x ⊗ X_y)ψ_CC equals (6.12)-(6.15) up to a sign, so the projectors are the source's
--   - reading: Chicken pay-offs A_CD = B_DC = 8, A_DC = B_CD = 2 as printed in Eqs. (6.63)-(6.64) → A_CD = B_DC = 2, A_DC = B_CD = 8 (the matrix of Fig. 6.8); reason: Fig. 6.8, the text below it (pure equilibria (C,D), (D,C), mixed pay-off 4) and Example 6.7 (P_B(D,Q) = 8, P_B(D,C) = 2) all require the figure; with the printed values C would be dominant and (C,C) the unique classical equilibrium
--   - reading: "(C, D) and (C, D) ... are no longer equilibrium solutions" → (C, D) and (D, C) are not Nash equilibria; reason: the two classical equilibria of p. 117 are (C, D) and (D, C); the repetition is a typo
--   - correction: "In fact (Q, Q) is now the unique Nash equilibrium" → the Nash equilibria are, up to (6.4), exactly (Q, Q) and (U(π/2,0), U(π/2,0)); the latter pays 4 to both and is not Pareto optimal, so (Q, Q) is the unique Pareto-optimal Nash equilibrium; reason: counterexample: U(π/2, 0) = U(π/2) ∈ S(6.1) ⊂ S(6.2) is the classical mixed strategy with p = 1/2, and against it P_A(U(θ,φ), U(π/2,0)) = 4(1 − 2 sin φ sin(θ/2) cos(θ/2)) ≤ 4 on S(6.2), with equality at the pair, and symmetrically for Bob; a 81×81 grid and 150 local searches over S(6.2) × S(6.2) find no other equilibrium (DISPROOF.md)
--   - reading: "This solution is not only the unique acceptable solution of the game, but it is also an equilibrium that is Pareto optimal" → (Q, Q) is Pareto optimal and is the unique Pareto-optimal Nash equilibrium up to (6.4); reason: under the correction, acceptability is carried by Pareto optimality: the other equilibrium is Pareto dominated by (Q, Q)
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, Example 6.7, p. 118

import Mathlib
import Definitions.hex_ef.hex_de.Def_EisertEntQIT_QuantumGames_TwoQubitGame

namespace EisertEntQIT.QuantumGames

/-- **Example 6.7** (corrected: `(Q, Q)` is not the only Nash equilibrium; the other one,
`(U(π/2, 0), U(π/2, 0))`, pays `4` and is Pareto dominated by `(Q, Q)`) (Eisert,
arXiv:quant-ph/0610253v1, p. 118). In the quantum Chicken game (pay-offs of Fig. 6.8) with initial
state `ψ_CC` and both players restricted to `S^(6.2)`:
* `(C, D)` and `(D, C)` are no longer Nash equilibria; `P_B(D, Q) = 8`, `P_B(D, C) = 2`;
* `(Q, Q)` is a Nash equilibrium with `P_A(Q, Q) = P_B(Q, Q) = 6`, and it is Pareto optimal;
* `(U(π/2, 0), U(π/2, 0))` (the classical mixed equilibrium, cooperation with probability `1/2`) is
  also a Nash equilibrium, with pay-off `4` to both, and it is not Pareto optimal;
* up to the equivalence (6.4) these are the only Nash equilibria, so `(Q, Q)` is the unique
  Pareto optimal Nash equilibrium. -/
theorem example_6_7 :
    ¬ IsNashEquilibrium S62 S62 chickenPayoffA chickenPayoffB opC opD ∧
    ¬ IsNashEquilibrium S62 S62 chickenPayoffA chickenPayoffB opD opC ∧
    chickenPayoffB opD opQ = 8 ∧ chickenPayoffB opD opC = 2 ∧
    IsNashEquilibrium S62 S62 chickenPayoffA chickenPayoffB opQ opQ ∧
    chickenPayoffA opQ opQ = 6 ∧ chickenPayoffB opQ opQ = 6 ∧
    IsParetoOptimal S62 S62 chickenPayoffA chickenPayoffB opQ opQ ∧
    IsNashEquilibrium S62 S62 chickenPayoffA chickenPayoffB
      (twoParam (Real.pi / 2) 0) (twoParam (Real.pi / 2) 0) ∧
    chickenPayoffA (twoParam (Real.pi / 2) 0) (twoParam (Real.pi / 2) 0) = 4 ∧
    chickenPayoffB (twoParam (Real.pi / 2) 0) (twoParam (Real.pi / 2) 0) = 4 ∧
    ¬ IsParetoOptimal S62 S62 chickenPayoffA chickenPayoffB
      (twoParam (Real.pi / 2) 0) (twoParam (Real.pi / 2) 0) ∧
    (∀ EA EB : Op, IsNashEquilibrium S62 S62 chickenPayoffA chickenPayoffB EA EB →
      (StrategyEquivA S62 chickenPayoffA chickenPayoffB EA opQ ∧
          StrategyEquivB S62 chickenPayoffA chickenPayoffB EB opQ) ∨
        (StrategyEquivA S62 chickenPayoffA chickenPayoffB EA (twoParam (Real.pi / 2) 0) ∧
          StrategyEquivB S62 chickenPayoffA chickenPayoffB EB (twoParam (Real.pi / 2) 0))) ∧
    (∀ EA EB : Op, IsNashEquilibrium S62 S62 chickenPayoffA chickenPayoffB EA EB →
      IsParetoOptimal S62 S62 chickenPayoffA chickenPayoffB EA EB →
      StrategyEquivA S62 chickenPayoffA chickenPayoffB EA opQ ∧
        StrategyEquivB S62 chickenPayoffA chickenPayoffB EB opQ) := by sorry

end EisertEntQIT.QuantumGames
