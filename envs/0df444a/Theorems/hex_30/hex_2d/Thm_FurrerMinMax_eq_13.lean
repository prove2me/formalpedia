-- Prove2me | Theorems.hex_30.hex_2d.Thm_FurrerMinMax_eq_13
-- name    : FurrerMinMax.eq_13
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:06:33.934921+00:00
-- url     : https://prove2.me/theorems/302d6384-897c-59a8-943f-ea6712864e20
-- title:
--   Eq. (13): $H_{\min}(\rho_{AB}|B)\le H_{\max}(\rho_{AB}|B)$ on separable Hilbert spaces
-- statement:
--   For every state $\rho_{AB}\in\mathcal S(H_A\otimes H_B)$ on separable Hilbert spaces, $H_{\min}(\rho_{AB}|B)\le H_{\max}(\rho_{AB}|B)$ in $[-\infty,+\infty]$.
--
--   Differences from the source:
--   - encoding: separable Hilbert spaces H_A, H_B, … and their tensor products → ℓ²(α), ℓ²(β), … over countable (finite or countably infinite) index types; H_A ⊗ H_B = ℓ²(α × β), regroupings of factors = regroupings of index types; reason: every separable Hilbert space is unitarily equivalent to ℓ²(ι) for a countable ι, and all quantities involved are unitarily invariant; finite dimensions are included
--   - encoding: entropies in [−∞, +∞], Λ in [0, ∞], limits in the extended reals → EReal-valued entropies, ℝ≥0∞-valued Λ, trace and trace norm, limits as Filter.Tendsto; reason: Lean convention; same values, ±∞ represented by ⊥/⊤
--   - encoding: H_max(ρ_AB|B) = −H_min(ρ_AC|C) for a purification ρ_ABC of ρ_AB (Eq. (3)) → supremum of −H_min(ρ_AC|C) over all purifications into the fixed ancilla H_C = ℓ²(α × β); reason: the value does not depend on the purification (p. 3), and this ancilla holds a purification of every operator in τ₁⁺(H_A ⊗ H_B), so the supremum is the paper's value
-- source:
--   arXiv:1004.1386v2, Eq., p. 4

import Mathlib
import Definitions.hex_79.hex_04.Def_FurrerMinMax_Entropies

set_option autoImplicit false

open scoped ENNReal InnerProductSpace
open Filter Topology

namespace FurrerMinMax

/-- Eq. (13) (arXiv:1004.1386v2, p. 4), ordering of min- and max-entropy. For every state
`ρ_AB ∈ S(H_A ⊗ H_B)` on separable Hilbert spaces, `H_min(ρ_AB|B) ≤ H_max(ρ_AB|B)` in `[−∞, +∞]`. -/
theorem eq_13 {α β : Type*} [Countable α] [Countable β] (ρ : Op (α × β)) (hρ : IsState ρ) :
    HminB ρ ≤ Hmax ρ := by sorry

end FurrerMinMax
