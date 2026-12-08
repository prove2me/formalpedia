-- Prove2me | Theorems.hex_2b.hex_15.Thm_FurrerMinMax_eq_33
-- name    : FurrerMinMax.eq_33
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:07:35.107082+00:00
-- url     : https://prove2.me/theorems/2b1599a9-98d1-5d90-904f-369776f01c43
-- title:
--   Eq. (33): $g(\rho_{XB}|B)=2^{-H_{\min}(\rho_{XB}|B)}$ for separable $H_B$
-- statement:
--   Let $X$ be a finite alphabet, $P_X$ a probability distribution on $X$, $\rho_B^x\in\mathcal S(H_B)$ states on a separable Hilbert space $H_B$, and $\rho_{XB}=\sum_xP_X(x)|x\rangle\langle x|\otimes\rho_B^x$ the classical-quantum state on $\mathbb C^X\otimes H_B$ (31). Then the guessing probability $g(\rho_{XB}|B)=\sup_{\{M_x\}}\sum_xP_X(x)\operatorname{tr}(\rho_B^xM_x)$ (32), the supremum over POVMs $\{M_x\}_{x\in X}$ on $H_B$, satisfies
--   $$g(\rho_{XB}|B)=2^{-H_{\min}(\rho_{XB}|B)}.\qquad(33)$$
--
--   Differences from the source:
--   - encoding: separable Hilbert spaces H_A, H_B, … and their tensor products → ℓ²(α), ℓ²(β), … over countable (finite or countably infinite) index types; H_A ⊗ H_B = ℓ²(α × β), regroupings of factors = regroupings of index types; reason: every separable Hilbert space is unitarily equivalent to ℓ²(ι) for a countable ι, and all quantities involved are unitarily invariant; finite dimensions are included
--   - encoding: entropies in [−∞, +∞], Λ in [0, ∞], limits in the extended reals → EReal-valued entropies, ℝ≥0∞-valued Λ, trace and trace norm, limits as Filter.Tendsto; reason: Lean convention; same values, ±∞ represented by ⊥/⊤
--   - encoding: H_X with orthonormal basis {|x⟩}_{x ∈ X} → ℓ²(X) with its standard basis; reason: unitarily equivalent; H_min is unitarily invariant on A
-- source:
--   arXiv:1004.1386v2, Eq., p. 9

import Mathlib
import Definitions.hex_95.hex_47.Def_FurrerMinMax_Operational

set_option autoImplicit false

open scoped ENNReal InnerProductSpace
open Filter Topology

namespace FurrerMinMax

/-- Eq. (33) for separable `H_B` (arXiv:1004.1386v2, p. 9). For a finite alphabet `X`, a probability
distribution `P_X` on `X`, states `ρ_B^x ∈ S(H_B)` and the classical-quantum state
`ρ_XB = Σ_x P_X(x) |x⟩⟨x| ⊗ ρ_B^x` on `H_X ⊗ H_B` (`H_X = ℂ^X`):
`g(ρ_XB|B) = 2^{−H_min(ρ_XB|B)}`, `g` the guessing probability (32). -/
theorem eq_33 {χ β : Type*} [Fintype χ] [Countable β] (P : χ → ℝ) (hP0 : ∀ x, 0 ≤ P x)
    (hP1 : ∑ x, P x = 1) (ρx : χ → Op β) (hρx : ∀ x, IsState (ρx x)) :
    guessProb P ρx = exp2 (-HminB (cqState P ρx)) := by sorry

end FurrerMinMax
