-- Prove2me | Theorems.hex_36.hex_9d.Thm_IndistCorr_proposition_5_2_prime
-- name    : IndistCorr.proposition_5_2_prime
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:06:26.210777+00:00
-- url     : https://prove2.me/theorems/369d1ad2-2336-5b8f-9977-37eed50fb4f2
-- title:
--   Proposition 5.2': every bosonic Slater witness has the canonical form $W=\tilde W-\varepsilon1_s$ with $R(\tilde W)=K(\delta)$, $\delta$ a $k$-edge state
-- statement:
--   Every bosonic Slater witness $W$ of class $k$ can be written in the canonical form
--   $$W=\tilde W-\varepsilon\,1_s\qquad(87)$$
--   such that $R(\tilde W)=K(\delta)$, where $\delta$ is a bosonic $k$-edge state and $0<\varepsilon\le\inf_{|\psi_{<k}\rangle}\langle\psi|\tilde W|\psi\rangle$.
--
--   Differences from the source:
--   - encoding: "can be written in the canonical form … such that …, where δ is a bosonic k-edge state" → ∃ W̃, ε, δ with W = W̃ − ε 1_s, R(W̃) = K(δ) (kernel inside the symmetric subspace), δ a k-edge state, 0 < ε ≤ sInf over normalized |ψ<k⟩ of ⟨ψ|W̃|ψ⟩; reason: existential reading of the canonical form; 1_s is the identity of the symmetric subspace
--   - encoding: |ψ_{<k}⟩, R(δ), operators acting in S(ℂ^K⊗ℂ^K) → IsLtVecB (normalized symmetric vector of Slater rank < k), rangeOp, operators supported on the symmetric subspace (first quantization); reason: the paper's objects (Definitions 5.2', 5.3'); same instances
-- source:
--   K. Eckert, J. Schliemann, D. Bruß, M. Lewenstein, Quantum Correlations in Systems of Indistinguishable Particles, arXiv:quant-ph/0203060v1, Proposition 5.2', p. 32 (PDF 32)

import Mathlib
import Definitions.hex_d7.hex_ea.Def_IndistCorr_Basic
import Definitions.hex_08.hex_5f.Def_IndistCorr_MixedStates

namespace IndistCorr

open Matrix
open scoped ComplexOrder Kronecker

/-- **Proposition 5.2'** (arXiv:quant-ph/0203060v1, p. 32). Every bosonic Slater witness `W` of
class `k` can be written in the canonical form `W = W̃ − ε 1_s` (87) with `R(W̃) = K(δ)` for a
bosonic `k`-edge state `δ`, and `0 < ε ≤ inf_{|ψ_{<k}⟩} ⟨ψ|W̃|ψ⟩`. -/
theorem proposition_5_2_prime (K k : ℕ) (W : Matrix (Fin K × Fin K) (Fin K × Fin K) ℂ)
    (hW : IsWitnessB K k W) :
    ∃ (Wt : Matrix (Fin K × Fin K) (Fin K × Fin K) ℂ) (ε : ℝ)
      (δ : Matrix (Fin K × Fin K) (Fin K × Fin K) ℂ),
      W = Wt - (ε : ℂ) • symId K ∧ rangeOp Wt = kerSym δ ∧ IsEdgeB K k δ ∧ 0 < ε ∧
        ε ≤ sInf {x : ℝ | ∃ ψ, IsLtVecB K k ψ ∧ x = expect Wt ψ} := by sorry

end IndistCorr
