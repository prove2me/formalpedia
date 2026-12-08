-- Prove2me | Theorems.hex_26.hex_69.Thm_FurrerMinMax_corollary_1
-- name    : FurrerMinMax.corollary_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:08:26.407476+00:00
-- url     : https://prove2.me/theorems/2669e049-0933-5ae9-bc5c-01f02cc540bc
-- title:
--   Corollary 1: quantum AEP $\lim_{\varepsilon\to0}\lim_{n\to\infty}\frac1nH^\varepsilon_{\min/\max}(\rho^{\otimes n}_{AB}|B^n)=H(\rho_{AB}|B)$ for finite-dimensional $A$
-- statement:
--   Let $H_A$ be finite-dimensional ($\dim H_A\ge1$) and $H_B$ separable. For every $\rho_{AB}\in\mathcal S(H_A\otimes H_B)$ (then $H(\rho_A)\le\log\dim H_A<\infty$):
--   $$\lim_{\varepsilon\to0}\lim_{n\to\infty}\frac1nH^\varepsilon_{\min}(\rho^{\otimes n}_{AB}|B^n)=H(\rho_{AB}|B),\qquad(48)$$
--   $$\lim_{\varepsilon\to0}\lim_{n\to\infty}\frac1nH^\varepsilon_{\max}(\rho^{\otimes n}_{AB}|B^n)=H(\rho_{AB}|B),\qquad(49)$$
--   where the inner limit is read as both $\liminf_{n\to\infty}$ and $\limsup_{n\to\infty}$: for each of $H^\varepsilon_{\min}$ and $H^\varepsilon_{\max}$, both $\liminf_n$ and $\limsup_n$ of $\frac1nH^\varepsilon(\rho^{\otimes n}_{AB}|B^n)$ tend to $H(\rho_{AB}|B)$ as $\varepsilon\to0^+$ (four convergences in $[-\infty,+\infty]$).
--
--   Differences from the source:
--   - encoding: separable Hilbert spaces H_A, H_B, … and their tensor products → ℓ²(α), ℓ²(β), … over countable (finite or countably infinite) index types; H_A ⊗ H_B = ℓ²(α × β), regroupings of factors = regroupings of index types; reason: every separable Hilbert space is unitarily equivalent to ℓ²(ι) for a countable ι, and all quantities involved are unitarily invariant; finite dimensions are included
--   - encoding: entropies in [−∞, +∞], Λ in [0, ∞], limits in the extended reals → EReal-valued entropies, ℝ≥0∞-valued Λ, trace and trace norm, limits as Filter.Tendsto; reason: Lean convention; same values, ±∞ represented by ⊥/⊤
--   - encoding: H_max(ρ_AB|B) = −H_min(ρ_AC|C) for a purification ρ_ABC of ρ_AB (Eq. (3)) → supremum of −H_min(ρ_AC|C) over all purifications into the fixed ancilla H_C = ℓ²(α × β); reason: the value does not depend on the purification (p. 3), and this ancilla holds a purification of every operator in τ₁⁺(H_A ⊗ H_B), so the supremum is the paper's value
--   - reading: relative entropy (40) with binary logarithms, Σ_{jk} |⟨a_j|b_k⟩|²(a_j log a_j − a_j log b_k + b_k − a_j) → Lindblad's formula in bits, (1/ln 2) Σ_{jk} |⟨a_j|b_k⟩|²(a_j ln a_j − a_j ln b_k + b_k − a_j) ∈ [0, ∞]; reason: with log₂ the summands can be negative (a = 1, b = 1.5), so the printed infinite double sum is not obviously defined; the two expressions differ by (1 − 1/ln 2)(tr σ − tr ρ), which is 0 for H(ρ_AB‖ρ_A ⊗ ρ_B) in (41) (equal traces), the only use in the paper
--   - encoding: H(ρ_AB|B) = H(ρ_A) − H(ρ_AB‖ρ_A ⊗ ρ_B) for H(ρ_A) < ∞ (41) → condEnt ρ = vnEnt(tr_B ρ) − relEnt(ρ, tr_B ρ ⊗ tr_A ρ) in EReal, the entropies computed from (any) eigen-decompositions; reason: same quantity; used only under H(ρ_A) < ∞
--   - reading: lim_{ε→0} lim_{n→∞} (1/n) H^ε(ρ^{⊗n}|B^n) = H(ρ_AB|B) → liminf_{n→∞} and limsup_{n→∞} of (1/n) H^ε(ρ^{⊗n}|B^n) both tend to H(ρ_AB|B) as ε → 0⁺; reason: the paper says (p. 11) it is "not clear under what conditions the limits n → ∞, ε → 0 exist", and its proof sandwiches (1/n)H^ε between (44) and (50); the reading is what the proof gives and equals the printed iterated limit whenever the inner limit exists
--   - encoding: H_A finite-dimensional → [Fintype α]; reason: a finite index type is a finite-dimensional ℓ²; d_A ≥ 1 follows from the hypothesis that ρ_AB is a state
--   - encoding: ε → 0 → ε → 0⁺ (nhdsWithin 0 (Ioi 0)); reason: the smooth entropies are defined for ε > 0 only (Definition 5)
-- source:
--   arXiv:1004.1386v2, Corollary 1, p. 12

import Mathlib
import Definitions.hex_1e.hex_08.Def_FurrerMinMax_Smooth

set_option autoImplicit false

open scoped ENNReal InnerProductSpace
open Filter Topology

namespace FurrerMinMax

/-- Corollary 1 (arXiv:1004.1386v2, p. 12), quantum asymptotic equipartition property. Let `H_A` be
finite-dimensional (`d_A ≥ 1`) and `H_B` separable. For every `ρ_AB ∈ S(H_A ⊗ H_B)`:
`lim_{ε→0} lim_{n→∞} (1/n) H^ε_min(ρ_AB^{⊗n}|B^n) = H(ρ_AB|B)` (48) and
`lim_{ε→0} lim_{n→∞} (1/n) H^ε_max(ρ_AB^{⊗n}|B^n) = H(ρ_AB|B)` (49), the inner limit read as
both `liminf_{n→∞}` and `limsup_{n→∞}` (four convergences as `ε → 0⁺`, in `[−∞, +∞]`). -/
theorem corollary_1 {α β : Type*} [Fintype α] [Countable β] (ρ : Op (α × β))
    (hρ : IsState ρ) :
    Tendsto (fun ε : ℝ => liminf (fun n : ℕ =>
        (((n : ℝ)⁻¹ : ℝ) : EReal) * HminSmooth ε (tpow n ρ)) atTop) (𝓝[>] 0)
        (𝓝 (condEnt ρ)) ∧
    Tendsto (fun ε : ℝ => limsup (fun n : ℕ =>
        (((n : ℝ)⁻¹ : ℝ) : EReal) * HminSmooth ε (tpow n ρ)) atTop) (𝓝[>] 0)
        (𝓝 (condEnt ρ)) ∧
    Tendsto (fun ε : ℝ => liminf (fun n : ℕ =>
        (((n : ℝ)⁻¹ : ℝ) : EReal) * HmaxSmooth ε (tpow n ρ)) atTop) (𝓝[>] 0)
        (𝓝 (condEnt ρ)) ∧
    Tendsto (fun ε : ℝ => limsup (fun n : ℕ =>
        (((n : ℝ)⁻¹ : ℝ) : EReal) * HmaxSmooth ε (tpow n ρ)) atTop) (𝓝[>] 0)
        (𝓝 (condEnt ρ)) := by sorry

end FurrerMinMax
