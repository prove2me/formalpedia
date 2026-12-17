-- Prove2me | Theorems.hex_02.hex_95.Thm_ShadowIncapacity_proposition_S12
-- name    : ShadowIncapacity.proposition_S12
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:20:59.145927+00:00
-- url     : https://prove2.me/theorems/02951f96-93be-51c8-ac45-9526554a1e43
-- title:
--   Proposition S12 — exact Kraus form Δ(τ) = (2/9) Σ_μ G_μ τ G_μ† of the outer defect
-- statement:
--   For every $\tau_A\in L(H_A)$, $\Delta(\tau_A)=\frac29\sum_{\mu=0}^2G_\mu\tau_AG_\mu^\dagger$ (S81), where $\Delta(\tau)=L_{\Lambda(\tau)}-J^\dagger\circ L_{\Lambda^c(\tau)}\circ J$ (S79) is written in the basis $E_{jk}\leftrightarrow|j\rangle_B|k\rangle_{B'}$ of $L(H_B)\simeq H_B\otimes H_{B'}$. Hence $\Delta:L(H_A)\to L(L(H_B))$ is completely positive.
--
--   Differences from the source:
--   - encoding: every finite-dimensional reference system R → R = Fin r (ℂ^r) for every r : ℕ, as the first tensor factor; reason: every finite-dimensional Hilbert space is isomorphic to some ℂ^r; same instances
--   - encoding: Δ(τ) ∈ L(L(H_B)) with L(H_B) ≃ H_B ⊗ H_B' via E_jk ↔ |j⟩|k⟩ → the matrix of Δ(τ) on B × B, [Δ(τ)]_{(j,k),(p,q)} = (Δ(τ)(E_pq))_{jk}, with CP for every reference Fin r; reason: the paper's own identification (p. S16); E_jk is an orthonormal basis of K_B
-- source:
--   arXiv:2607.24693v3, Proposition S12, p. S16, PDF 25

import Mathlib
import Definitions.hex_01.hex_53.Def_ShadowIncapacity_Orders
import Definitions.hex_62.hex_72.Def_ShadowIncapacity_Qutrit

namespace ShadowIncapacity

open Matrix
open scoped ComplexOrder Kronecker BigOperators
open BenyOreshkov.AQEC (stinespringMap stinespringComp)

/-- **Proposition S12** (Exact CP defect; arXiv:2607.24693v3, p. S16). For every `τ_A ∈ L(H_A)`,
`Δ(τ_A) = (2/9) Σ_{μ=0}^{2} G_μ τ_A G_μ†` (S81), where `Δ(τ) = L_{Λ(τ)} − J† ∘ L_{Λ^c(τ)} ∘ J` (S79)
is written as a matrix on `H_B ⊗ H_{B'}` via `E_{jk} ↔ |j⟩|k⟩`. Hence `Δ : L(H_A) → L(L(H_B))` is
completely positive. -/
theorem proposition_S12 :
    (∀ τ : Op (Fin 3), outerDefect Λ Λc Jsh τ = (2 / 9 : ℂ) • ∑ μ : Fin 3, Gμ μ * τ * (Gμ μ)ᴴ) ∧
    IsCP (outerDefect Λ Λc Jsh) := by sorry

end ShadowIncapacity
