-- Prove2me | Theorems.hex_03.hex_34.Thm_SymBreakQGT_bound_asymmetry_eq_24_25
-- name    : SymBreakQGT.bound_asymmetry_eq_24_25
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T12:03:03.604722+00:00
-- url     : https://prove2.me/theorems/03346c9c-f33c-5594-a09b-7afd73f58348
-- title:
--   Eqs. (24)-(25) — U(1) clocks: D_ϕ(ρ) = Q^1_ρ/Var_ϕ(H_ϕ), and D_ϕ(ρ) = 0 ⇔ Q^1_ρ = 0 ⇔ [Π_ρ, H] = 0
-- statement:
--   **Bound asymmetry criterion, Eqs. (24)-(25)** (arXiv:2609.11926v3, Section IV A, p. 6). Let
--   `G = U(1)`, `ϕ` a pure asymmetric state (clock) with Hamiltonian `H_ϕ`, `ρ` a state with the same
--   symmetry subgroup and Hamiltonian `H` (`U(e^{iθ}) = e^{−iHθ}`). Then `Q^q_ϕ = Var_ϕ(H_ϕ)` for every
--   `q ∈ [0, 1]`, the distillation yield is `D_ϕ(ρ) = R(ρ → ϕ) = Q^1_ρ/Q^1_ϕ = Q^1_ρ/Var_ϕ(H_ϕ)` (24), and
--   `D_ϕ(ρ) = 0 ⇔ Q^1_ρ = 0 ⇔ [Π_ρ, H] = 0` (25).
--
--   Differences from the source:
--   - encoding: G = U(1) with U(e^{iθ}) = e^{−iHθ} → Mathlib's Circle; the QGT is taken along the tangent vector of θ ↦ e^{iθ} at 0 (thetaTangent); reason: the coordinate θ of (E.1)
--   - encoding: R(ρ→ρ′) and sup{r ≥ 0 : …} with values in [0, ∞] → ℝ≥0∞-valued convRate / supRatio (sSup of an empty set is 0, of an unbounded set ⊤); reason: the rate can be +∞; same values
--   - encoding: Q^q_ρ := q(1−q)F^{f_q}_ρ for q ∈ (0,1), extended to q = 0, 1 by continuity → the regularized closed form (A.35) on [0, 1] (QGT); reason: equals q(1−q)F^{f_q} on (0,1) and the limits (A.36) at the endpoints; same tensors
--   - encoding: ϕ pure asymmetric; Hamiltonians H, H_ϕ → ϕ² = ϕ and ∃ g, 𝒰_g(ϕ) ≠ ϕ; U(e^{iθ}) = exp(−iθH) for all θ; reason: convention (E.1)
-- source:
--   K. Yamaguchi, H. Tajima, Quantifying Symmetry Breaking with Metric Adjusted Quantum Geometric Tensors, arXiv:2609.11926v3, Bound asymmetry criterion, Eqs. (24)-(25) (Section IV A, p. 6), p. 6

import Mathlib
import Definitions.hex_fc.hex_7d.Def_SymBreakQGT_Basic
import Definitions.hex_7f.hex_c1.Def_SymBreakQGT_MetricQGT
import Definitions.hex_49.hex_48.Def_SymBreakQGT_Examples

open Matrix Filter Asymptotics
open scoped ComplexOrder Manifold ContDiff Topology ENNReal

namespace SymBreakQGT

/-- **Bound asymmetry criterion, Eqs. (24)-(25)** (arXiv:2609.11926v3, Section IV A, p. 6). Let
`G = U(1)`, `ϕ` a pure asymmetric state (clock) with Hamiltonian `H_ϕ`, `ρ` a state with the same
symmetry subgroup and Hamiltonian `H` (`U(e^{iθ}) = e^{−iHθ}`). Then `Q^q_ϕ = Var_ϕ(H_ϕ)` for every
`q ∈ [0, 1]`, the distillation yield is `D_ϕ(ρ) = R(ρ → ϕ) = Q^1_ρ/Q^1_ϕ = Q^1_ρ/Var_ϕ(H_ϕ)` (24), and
`D_ϕ(ρ) = 0 ⇔ Q^1_ρ = 0 ⇔ [Π_ρ, H] = 0` (25). -/
theorem bound_asymmetry_eq_24_25 {d d' : Type} [Fintype d] [DecidableEq d] [Fintype d']
    [DecidableEq d'] (U : Circle → Matrix d d ℂ) (Uϕ : Circle → Matrix d' d' ℂ)
    (H : Matrix d d ℂ) (Hϕ : Matrix d' d' ℂ) (hH : H.IsHermitian) (hHϕ : Hϕ.IsHermitian)
    (hU : IsUnitaryRep U) (hUϕ : IsUnitaryRep Uϕ)
    (hUH : ∀ θ : ℝ, U (Circle.exp θ) = NormedSpace.exp ((-(Complex.I * θ)) • H))
    (hUϕH : ∀ θ : ℝ, Uϕ (Circle.exp θ) = NormedSpace.exp ((-(Complex.I * θ)) • Hϕ))
    (ρ : Matrix d d ℂ) (ϕ : Matrix d' d' ℂ) (hρ : IsState ρ) (hϕ : IsState ϕ) (hϕpure : ϕ * ϕ = ϕ)
    (hasym : ∃ g, conjAct Uϕ g ϕ ≠ ϕ) (hsym : Sym U ρ = Sym Uϕ ϕ) :
    let Var : ℝ := (ϕ * Hϕ ^ 2).trace.re - ((ϕ * Hϕ).trace.re) ^ 2
    (∀ q ∈ Set.Icc (0 : ℝ) 1, scalarQGT Uϕ ϕ q = (Var : ℂ)) ∧
    convRate U Uϕ ρ ϕ = ENNReal.ofReal ((scalarQGT U ρ 1).re / (scalarQGT Uϕ ϕ 1).re) ∧
    convRate U Uϕ ρ ϕ = ENNReal.ofReal ((scalarQGT U ρ 1).re / Var) ∧
    (convRate U Uϕ ρ ϕ = 0 ↔ scalarQGT U ρ 1 = 0) ∧
    (scalarQGT U ρ 1 = 0 ↔ supportProj ρ * H = H * supportProj ρ) := by sorry

end SymBreakQGT
