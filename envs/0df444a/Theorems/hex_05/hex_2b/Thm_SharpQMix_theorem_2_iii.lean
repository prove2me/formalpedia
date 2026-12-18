-- Prove2me | Theorems.hex_05.hex_2b.Thm_SharpQMix_theorem_2_iii
-- name    : SharpQMix.theorem_2_iii
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:44:19.647918+00:00
-- url     : https://prove2.me/theorems/052ba41c-07b2-5953-8d20-0e869e2bf869
-- title:
--   Theorem 2 (iii) — small incremental entangling: $|\Gamma(H,\psi)|\le d^2h_2(1/d^2)\|H\|\le(2\log d+1)\|H\|$
-- statement:
--   In finite dimension, let $|\psi\rangle\in\mathcal H_a\otimes\mathcal H_A\otimes\mathcal H_B\otimes\mathcal H_b$ be a pure state (unit vector), with ancillas $a,b$ of arbitrary dimension, and $H=H_{AB}$ a Hermitian interaction acting on $A\otimes B$. Let $\psi(t)=e^{-itH}\psi$ and let the **entangling rate** $\Gamma(H,\psi)$ be the derivative at $t=0$ of the entanglement entropy $S(\operatorname{Tr}_{Bb}|\psi(t)\rangle\langle\psi(t)|)$ across the cut $aA\,|\,Bb$. Then the rate exists and, with $d=\min\{\dim A,\dim B\}$,
--
--   $$
--   |\Gamma(H,\psi)|\le d^2h_2\!\left(\tfrac1{d^2}\right)\|H\|\le(2\log d+1)\|H\|.
--   $$
--
--   This proves Kitaev's small incremental entangling bound with an explicit constant.
--
--   Differences from the source:
--   - encoding: rate $\frac{d}{dt}S(\bar\rho(t))|_{t=0}$ → existence of $\Lambda$ with `HasDerivAt` of $t\mapsto S(\bar\rho(t))$ at $0$, stated in the conclusion; reason: the rate is the derivative; asserting it exists avoids the junk value of `deriv` at a non-differentiable point
--   - encoding: $S(\rho)=-\operatorname{Tr}\rho\log\rho$ → the published `FuchsThesis.Holevo.vnEntropy`, $-\sum_j\lambda_j\ln\lambda_j$ over the eigenvalues; reason: the same function on Hermitian matrices, natural logarithm and $0\log0=0$
--   - encoding: $\|H\|$ → operator norm of $H$ on $\mathbb C^n$ with the Euclidean norm; reason: the paper's operator norm (p. 1)
--   - reading: 'instantaneous change of the entanglement entropy' of $\psi$ 'evolving under' $H$ → derivative at $0$ of $t\mapsto S(\operatorname{Tr}_{Bb}|e^{-itH}\psi\rangle\langle e^{-itH}\psi|)$; reason: the source fixes no sign convention; the opposite sign negates $\Gamma$ and leaves $|\Gamma|$ unchanged
--   - encoding: $\mathcal H_a\otimes\mathcal H_A\otimes\mathcal H_B\otimes\mathcal H_b$ and $H$ acting on it → vectors indexed by $(a\times A)\times(B\times b)$; $H$ acts as $\mathbf 1_a\otimes H_{AB}\otimes\mathbf 1_b$ and $\|H\|$ is the operator norm of $H_{AB}$; reason: the norm of $\mathbf 1_a\otimes H_{AB}\otimes\mathbf 1_b$ equals that of $H_{AB}$ (the ancillas are nonempty since $\psi$ is a unit vector)
-- source:
--   A. Stottmeister, Sharp Quantum Entropy Mixing Rates and the Operator Layer Cake Theorem, arXiv:2609.39814v1, Theorem 2 (iii), p. 3 (PDF p. 3)

import Mathlib
import Definitions.hex_a1.hex_b3.Def_SharpQMix_Matrix
import Definitions.hex_7a.hex_50.Def_SharpQMix_Rates
import Definitions.hex_3d.hex_7a.Def_FuchsThesis_Holevo_vnEntropy

open Matrix
open scoped ComplexOrder

namespace SharpQMix

/-- **Theorem 2 (iii)** (arXiv:2609.39814v1, Eq. (23), p. 3). In finite dimension, for every pure
state `|ψ⟩ ∈ H_a ⊗ H_A ⊗ H_B ⊗ H_b` and bipartite interaction `H = H_AB` (acting as
`1_a ⊗ H_AB ⊗ 1_b`), the entangling rate `Γ(H, ψ) = d/dt S(Tr_{Bb} |ψ(t)⟩⟨ψ(t)|)|_{t=0}`,
`ψ(t) = e^{−itH} ψ`, across the cut `aA | Bb` exists and
`|Γ(H, ψ)| ≤ d² h₂(1/d²) ‖H‖ ≤ (2 log d + 1) ‖H‖` with `d = min{dim A, dim B}`. -/
theorem theorem_2_iii {a A B b : Type} [Fintype a] [Fintype A] [Fintype B] [Fintype b]
    [DecidableEq a] [DecidableEq A] [DecidableEq B] [DecidableEq b]
    (HAB : Matrix (A × B) (A × B) ℂ) (hH : HAB.IsHermitian)
    (ψ : (a × A) × (B × b) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    ∃ Γ : ℝ, HasDerivAt (fun t => FuchsThesis.Holevo.vnEntropy (reducedState HAB ψ t)) Γ 0 ∧
      |Γ| ≤ ((min (Fintype.card A) (Fintype.card B) : ℕ) : ℝ) ^ 2 *
          Real.binEntropy (1 / ((min (Fintype.card A) (Fintype.card B) : ℕ) : ℝ) ^ 2) * opNorm HAB ∧
      ((min (Fintype.card A) (Fintype.card B) : ℕ) : ℝ) ^ 2 *
          Real.binEntropy (1 / ((min (Fintype.card A) (Fintype.card B) : ℕ) : ℝ) ^ 2) * opNorm HAB ≤
        (2 * Real.log ((min (Fintype.card A) (Fintype.card B) : ℕ) : ℝ) + 1) * opNorm HAB := by sorry

end SharpQMix
