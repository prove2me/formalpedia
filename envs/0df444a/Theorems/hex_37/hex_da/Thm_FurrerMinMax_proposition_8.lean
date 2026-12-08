-- Prove2me | Theorems.hex_37.hex_da.Thm_FurrerMinMax_proposition_8
-- name    : FurrerMinMax.proposition_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:08:26.91176+00:00
-- url     : https://prove2.me/theorems/37dadb77-a8f2-569d-94aa-a75006eea287
-- title:
--   Proposition 8: $\frac1nH^\varepsilon_{\min}(\rho^{\otimes n}|B^n)\ge H(\rho_{AB}|B)-\frac4{\sqrt n}\log\eta\sqrt{\log\frac2{\varepsilon^2}}$ and the mirror bound for $H^\varepsilon_{\max}$
-- statement:
--   Let $\rho_{AB}\in\mathcal S(H_A\otimes H_B)$ (separable spaces) with $H(\rho_A)<\infty$, and $\eta=2^{-\frac12H_{\min}(\rho_{AB}|B)}+2^{\frac12H_{\max}(\rho_{AB}|B)}+1\in(1,+\infty]$. For every $\varepsilon>0$ and every integer $n\ge1$ with $n\ge\frac85\log\frac2{\varepsilon^2}$ (log binary):
--   $$\frac1nH^\varepsilon_{\min}(\rho_{AB}^{\otimes n}|B^n)\ge H(\rho_{AB}|B)-\frac4{\sqrt n}\log(\eta)\sqrt{\log\frac2{\varepsilon^2}},\qquad(44)$$
--   $$\frac1nH^\varepsilon_{\max}(\rho_{AB}^{\otimes n}|B^n)\le H(\rho_{AB}|B)+\frac4{\sqrt n}\log(\eta)\sqrt{\log\frac2{\varepsilon^2}},\qquad(45)$$
--   with $\rho_{AB}^{\otimes n}$ on $H_A^{\otimes n}\otimes H_B^{\otimes n}$, inequalities in $[-\infty,+\infty]$, and $H(\rho_{AB}|B)$ the conditional von Neumann entropy (41). The constants $8/5$, $4$ and $\eta$ are the paper's.
--
--   Differences from the source:
--   - encoding: separable Hilbert spaces H_A, H_B, … and their tensor products → ℓ²(α), ℓ²(β), … over countable (finite or countably infinite) index types; H_A ⊗ H_B = ℓ²(α × β), regroupings of factors = regroupings of index types; reason: every separable Hilbert space is unitarily equivalent to ℓ²(ι) for a countable ι, and all quantities involved are unitarily invariant; finite dimensions are included
--   - encoding: entropies in [−∞, +∞], Λ in [0, ∞], limits in the extended reals → EReal-valued entropies, ℝ≥0∞-valued Λ, trace and trace norm, limits as Filter.Tendsto; reason: Lean convention; same values, ±∞ represented by ⊥/⊤
--   - encoding: H_max(ρ_AB|B) = −H_min(ρ_AC|C) for a purification ρ_ABC of ρ_AB (Eq. (3)) → supremum of −H_min(ρ_AC|C) over all purifications into the fixed ancilla H_C = ℓ²(α × β); reason: the value does not depend on the purification (p. 3), and this ancilla holds a purification of every operator in τ₁⁺(H_A ⊗ H_B), so the supremum is the paper's value
--   - reading: relative entropy (40) with binary logarithms, Σ_{jk} |⟨a_j|b_k⟩|²(a_j log a_j − a_j log b_k + b_k − a_j) → Lindblad's formula in bits, (1/ln 2) Σ_{jk} |⟨a_j|b_k⟩|²(a_j ln a_j − a_j ln b_k + b_k − a_j) ∈ [0, ∞]; reason: with log₂ the summands can be negative (a = 1, b = 1.5), so the printed infinite double sum is not obviously defined; the two expressions differ by (1 − 1/ln 2)(tr σ − tr ρ), which is 0 for H(ρ_AB‖ρ_A ⊗ ρ_B) in (41) (equal traces), the only use in the paper
--   - encoding: H(ρ_AB|B) = H(ρ_A) − H(ρ_AB‖ρ_A ⊗ ρ_B) for H(ρ_A) < ∞ (41) → condEnt ρ = vnEnt(tr_B ρ) − relEnt(ρ, tr_B ρ ⊗ tr_A ρ) in EReal, the entropies computed from (any) eigen-decompositions; reason: same quantity; used only under H(ρ_A) < ∞
--   - encoding: n (the number of copies) → n : ℕ with 1 ≤ n; reason: ρ^{⊗n} and 1/n require a positive integer; n ≥ (8/5) log(2/ε²) is kept with equality
--   - encoding: √(log(2/ε²)) → Real.sqrt, which is 0 for a nonpositive radicand (ε ≥ √2); reason: for ε ≥ 1 the ball B^ε contains 0, so H^ε_min = +∞ and H^ε_max = −∞ and both bounds hold for every finite or infinite right side; no case is excluded
--   - encoding: η ∈ (1, +∞] and log η → η ∈ ℝ≥0∞, log₂ η ∈ EReal, products in EReal (with ⊤ · 0 = 0); reason: η = +∞ is covered: the bounds then read H − ∞ and H + ∞ (or H when the square root is 0, see above)
--   - encoding: ρ^{⊗n}_AB conditioned on B^n → tpow n ρ on ℓ²((Fin n → α) × (Fin n → β)); reason: the regrouping (H_A ⊗ H_B)^{⊗n} ≅ H_A^{⊗n} ⊗ H_B^{⊗n} used by the paper
-- source:
--   arXiv:1004.1386v2, Proposition 8, p. 11

import Mathlib
import Definitions.hex_1e.hex_08.Def_FurrerMinMax_Smooth

set_option autoImplicit false

open scoped ENNReal InnerProductSpace
open Filter Topology

namespace FurrerMinMax

/-- Proposition 8 (arXiv:1004.1386v2, p. 11). Let `ρ_AB ∈ S(H_A ⊗ H_B)` with `H(ρ_A) < ∞`. For every
`ε > 0` and every integer `n ≥ 1` with `n ≥ (8/5) log(2/ε²)`:
`(1/n) H^ε_min(ρ_AB^{⊗n}|B^n) ≥ H(ρ_AB|B) − (4/√n) log(η) √(log(2/ε²))` (44) and
`(1/n) H^ε_max(ρ_AB^{⊗n}|B^n) ≤ H(ρ_AB|B) + (4/√n) log(η) √(log(2/ε²))` (45),
where `η = 2^{−H_min(ρ_AB|B)/2} + 2^{H_max(ρ_AB|B)/2} + 1 ∈ (1, +∞]`; `log` is binary; inequalities
in `[−∞, +∞]` (`√` of a nonpositive radicand is `0`). -/
theorem proposition_8 {α β : Type*} [Countable α] [Countable β] (ρ : Op (α × β))
    (hρ : IsState ρ) (hfin : vnEnt (ptrR ρ) < ⊤) (ε : ℝ) (hε : 0 < ε) (n : ℕ) (hn1 : 1 ≤ n)
    (hn : (8 / 5 : ℝ) * Real.logb 2 (2 / ε ^ 2) ≤ n) :
    let η : ℝ≥0∞ := exp2 (-HminB ρ * (((1 : ℝ) / 2 : ℝ) : EReal)) +
      exp2 (Hmax ρ * (((1 : ℝ) / 2 : ℝ) : EReal)) + 1
    let δ : EReal := ((4 / Real.sqrt n : ℝ) : EReal) * log2 η *
      ((Real.sqrt (Real.logb 2 (2 / ε ^ 2)) : ℝ) : EReal)
    condEnt ρ - δ ≤ (((n : ℝ)⁻¹ : ℝ) : EReal) * HminSmooth ε (tpow n ρ) ∧
      (((n : ℝ)⁻¹ : ℝ) : EReal) * HmaxSmooth ε (tpow n ρ) ≤ condEnt ρ + δ := by sorry

end FurrerMinMax
