-- Prove2me | Theorems.hex_2c.hex_93.Thm_FurrerMinMax_lemma_1
-- name    : FurrerMinMax.lemma_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:06:35.939782+00:00
-- url     : https://prove2.me/theorems/2c93abf9-5510-579d-9617-036784a55ebd
-- title:
--   Lemma 1: $H_{\min}(|\psi\rangle\langle\psi|\,|B)=-2\log\operatorname{tr}\sqrt{\rho_A}$
-- statement:
--   For every vector $\psi\in H_A\otimes H_B$ (separable spaces, $H_B\ne0$) and $\rho_{AB}=|\psi\rangle\langle\psi|$, with $\rho_A=\operatorname{tr}_B\rho_{AB}$ and $\operatorname{tr}\sqrt{\rho_A}\in[0,+\infty]$:
--   $$H_{\min}(\rho_{AB}|B)=-2\log\operatorname{tr}\sqrt{\rho_A}\qquad(18),$$
--   which is $-\infty$ when $\sqrt{\rho_A}$ is not trace class.
--
--   Differences from the source:
--   - encoding: separable Hilbert spaces H_A, H_B, … and their tensor products → ℓ²(α), ℓ²(β), … over countable (finite or countably infinite) index types; H_A ⊗ H_B = ℓ²(α × β), regroupings of factors = regroupings of index types; reason: every separable Hilbert space is unitarily equivalent to ℓ²(ι) for a countable ι, and all quantities involved are unitarily invariant; finite dimensions are included
--   - encoding: entropies in [−∞, +∞], Λ in [0, ∞], limits in the extended reals → EReal-valued entropies, ℝ≥0∞-valued Λ, trace and trace norm, limits as Filter.Tendsto; reason: Lean convention; same values, ±∞ represented by ⊥/⊤
--   - encoding: H_B separable (possibly zero) → H_B nonzero ([Nonempty β]); reason: on the zero space there are no states and (2) is an empty supremum; only the zero space is excluded
-- source:
--   arXiv:1004.1386v2, Lemma 1, p. 5

import Mathlib
import Definitions.hex_79.hex_04.Def_FurrerMinMax_Entropies

set_option autoImplicit false

open scoped ENNReal InnerProductSpace
open Filter Topology

namespace FurrerMinMax

/-- Lemma 1 (arXiv:1004.1386v2, p. 5). For every vector `ψ ∈ H_A ⊗ H_B` (separable, `H_B ≠ 0`) and
`ρ_AB = |ψ⟩⟨ψ|`: `H_min(ρ_AB|B) = −2 log tr √ρ_A`, with `ρ_A = tr_B ρ_AB`,
`tr √ρ_A ∈ [0, +∞]` and the right side `−∞` when `√ρ_A` is not trace class. -/
theorem lemma_1 {α β : Type*} [Countable α] [Countable β] [Nonempty β] (ψ : Hil (α × β)) :
    HminB (ketbra ψ) = -((2 : EReal) * log2 (trPos (sqrtOp (ptrR (ketbra ψ))))) := by sorry

end FurrerMinMax
