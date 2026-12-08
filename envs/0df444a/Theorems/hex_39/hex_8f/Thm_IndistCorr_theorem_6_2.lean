-- Prove2me | Theorems.hex_39.hex_8f.Thm_IndistCorr_theorem_6_2
-- name    : IndistCorr.theorem_6_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:03.671674+00:00
-- url     : https://prove2.me/theorems/398f6e49-76a8-59d1-820c-1aeb7f08000f
-- title:
--   Theorem 6.2: a PPT bosonic $N$-qubit state ($N\le3$, or rank $\le N$) is separable
-- statement:
--   Let $\rho$ be a bosonic mixed state acting in the symmetric $N$-qubit space $S(\mathbb C^2\otimes\dots\otimes\mathbb C^2)$, $N\ge1$, treated as a symmetrized space of Alice, Bob, Charlie, …, and suppose that $\rho$ has a positive partial transpose with respect to Alice. If $N>3$, assume in addition $r(\rho)\le N$. Then $\rho$ is separable: $\rho=\sum_ip_i\,|e_i\rangle^{\otimes N}\langle e_i|^{\otimes N}$ is a finite convex combination with normalized $e_i\in\mathbb C^2$.
--
--   Differences from the source:
--   - encoding: bosonic mixed state on S(ℂ²⊗…⊗ℂ²); PPT with respect to Alice → density matrix on (ℂ²)^{⊗N}, N = n + 1, invariant under permutations of the factors on both sides; partial transpose on the first qubit positive semidefinite; reason: the symmetric subspace is the permutation-invariant subspace; same states
--   - reading: "ρ is separable" → finite convex combination of |e⟩^{⊗N}⟨e|^{⊗N}; reason: in bosonic systems Sl₁ is the set of separable states (p. 30) and the proof concludes ρ = Σ pᵢ|eᵢ,…,eᵢ⟩⟨eᵢ,…,eᵢ| (p. 34); a separable state supported on the symmetric subspace has this form
--   - generalization: N-qubit space of Alice, Bob, Charlie, … (N ≥ 2 implicit) → every N ≥ 1; reason: at N = 1 the partial transpose is the transpose, positive for every state, and the statement is the spectral theorem; for N ≥ 2 it is the source's claim
-- source:
--   K. Eckert, J. Schliemann, D. Bruß, M. Lewenstein, Quantum Correlations in Systems of Indistinguishable Particles, arXiv:quant-ph/0203060v1, Theorem 6.2, p. 33 (PDF 33)

import Mathlib
import Definitions.hex_d7.hex_ea.Def_IndistCorr_Basic
import Definitions.hex_08.hex_5f.Def_IndistCorr_MixedStates

namespace IndistCorr

open Matrix
open scoped ComplexOrder Kronecker

/-- **Theorem 6.2** (arXiv:quant-ph/0203060v1, p. 33). Let `ρ` be a bosonic mixed state on the
symmetric `N`-qubit space `S(ℂ²⊗…⊗ℂ²)` (`N = n + 1 ≥ 1`; `N = 1` is included, where the statement is the spectral theorem) with positive partial transpose with
respect to the first qubit (Alice). If `N > 3`, assume in addition `r(ρ) ≤ N`. Then `ρ` is
separable: a convex combination of projectors onto `|e⟩^{⊗N}`. -/
theorem theorem_6_2 (n : ℕ)
    (ρ : Matrix (Fin (n + 1) → Fin 2) (Fin (n + 1) → Fin 2) ℂ) (hρ : IsDensity ρ)
    (hsym : IsSymOpN ρ) (hppt : (partialTransposeFirst ρ).PosSemidef)
    (hrank : 3 < n + 1 → ρ.rank ≤ n + 1) :
    IsSymSeparableN ρ := by sorry

end IndistCorr
