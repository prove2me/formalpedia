-- Prove2me | Theorems.hex_12.hex_7b.Thm_EisertEntQIT_QuantumGames_example_6_6
-- name    : EisertEntQIT.QuantumGames.example_6_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:09:38.805761+00:00
-- url     : https://prove2.me/theorems/127b55d3-b3e1-5789-b577-fbe855b6e2ec
-- title:
--   Example 6.6 — with $S^{(6.1)}$ the quantum Chicken game is the classical one in randomized strategies and keeps exactly the two classical pure equilibria $(C,D)$, $(D,C)$
-- statement:
--   Quantum Chicken game (pay-offs of Fig. 6.8: $(C,C)\mapsto(6,6)$, $(C,D)\mapsto(2,8)$, $(D,C)\mapsto(8,2)$, $(D,D)\mapsto(0,0)$) with initial state $\psi_{CC}$, both players restricted to $S^{(6.1)}=\{U(\theta):\theta\in[0,\pi]\}$. Then $C=U(0)$ and $D=U(\pi)$ (6.66); for all $\theta_A,\theta_B\in[0,\pi]$ the expected pay-offs are those of the classical Chicken game in randomized strategies, $P_A=\sum_{x,y}A_{xy}p_xq_y$, $P_B=\sum_{x,y}B_{xy}p_xq_y$ with $(p_C,p_D)=(\cos^2\frac{\theta_A}2,\sin^2\frac{\theta_A}2)$, $(q_C,q_D)=(\cos^2\frac{\theta_B}2,\sin^2\frac{\theta_B}2)$; and among the classical pure strategy pairs, $(X,Y)\in\{C,D\}^2$ is a Nash equilibrium of the $S^{(6.1)}$ game if and only if $X\ne Y$, i.e. exactly $(C,D)$ and $(D,C)$.
--
--   Differences from the source:
--   - encoding: a quantum strategy E ≃ U, measurement projectors π_xy built from the vectors (6.12)-(6.15) → the strategy is its 2×2 matrix U; π_xy = |ψ_xy⟩⟨ψ_xy| with ψ_xy = (X_x ⊗ X_y)ψ_CC, X_C = C, X_D = D; reason: the pay-offs depend only on (U ⊗ V)ρ(U ⊗ V)†, and (X_x ⊗ X_y)ψ_CC equals (6.12)-(6.15) up to a sign, so the projectors are the source's
--   - reading: Chicken pay-offs A_CD = B_DC = 8, A_DC = B_CD = 2 as printed in Eqs. (6.63)-(6.64) → A_CD = B_DC = 2, A_DC = B_CD = 8 (the matrix of Fig. 6.8); reason: Fig. 6.8, the text below it (pure equilibria (C,D), (D,C), mixed pay-off 4) and Example 6.7 (P_B(D,Q) = 8, P_B(D,C) = 2) all require the figure; with the printed values C would be dominant and (C,C) the unique classical equilibrium
--   - reading: "still two Nash equilibria in pure strategies are present" → for X, Y ∈ {C, D}: (X, Y) is a Nash equilibrium of the S(6.1) game iff X ≠ Y; reason: "pure strategies" are the classical pure strategies C, D; the S(6.1) game also has the equilibrium (U(π/2), U(π/2)), the classical mixed equilibrium of p. 117, which the sentence does not count
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, Example 6.6, p. 118

import Mathlib
import Definitions.hex_ef.hex_de.Def_EisertEntQIT_QuantumGames_TwoQubitGame

namespace EisertEntQIT.QuantumGames

/-- **Example 6.6** (Eisert, arXiv:quant-ph/0610253v1, p. 118). In the quantum Chicken game
(pay-offs of Fig. 6.8) with initial state `ψ_CC` and both players restricted to
`S^(6.1) = {U(θ) : θ ∈ [0, π]}`: `C = U(0)`, `D = U(π)` (6.66); the quantum game yields the
expected pay-offs of the classical Chicken game in randomized strategies with cooperation
probabilities `cos²(θ_A/2)`, `cos²(θ_B/2)`; and among the classical pure strategies exactly the two
pairs `(C, D)` and `(D, C)` are Nash equilibria. -/
theorem example_6_6 :
    opC = rot 0 ∧ opD = rot Real.pi ∧
    (∀ θA ∈ Set.Icc 0 Real.pi, ∀ θB ∈ Set.Icc 0 Real.pi,
      chickenPayoffA (rot θA) (rot θB) =
          ∑ x : Fin 2, ∑ y : Fin 2, chickenTableA x y *
            (![Real.cos (θA / 2) ^ 2, Real.sin (θA / 2) ^ 2] x *
              ![Real.cos (θB / 2) ^ 2, Real.sin (θB / 2) ^ 2] y) ∧
      chickenPayoffB (rot θA) (rot θB) =
          ∑ x : Fin 2, ∑ y : Fin 2, chickenTableB x y *
            (![Real.cos (θA / 2) ^ 2, Real.sin (θA / 2) ^ 2] x *
              ![Real.cos (θB / 2) ^ 2, Real.sin (θB / 2) ^ 2] y)) ∧
    (∀ x y : Fin 2,
      IsNashEquilibrium S61 S61 chickenPayoffA chickenPayoffB (classicalOp x) (classicalOp y) ↔
        x ≠ y) := by sorry

end EisertEntQIT.QuantumGames
