-- Prove2me | Theorems.hex_30.hex_da.Thm_WitnessExpansion_eq_89
-- name    : WitnessExpansion.eq_89
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:54:54.334225+00:00
-- url     : https://prove2.me/theorems/30da8d56-f4cc-5210-ac00-a9687f90421a
-- title:
--   Eq. (89) — convex Gaussian states have fidelity at most $2^{-\lfloor n/4\rfloor}$ with $P_n$
-- statement:
--   For $n\ge4$, every convex Gaussian state $\sigma\in\mathrm{Conv}(G_n)$ satisfies $\mathrm{Tr}(\sigma P_n)\le2^{-\lfloor n/4\rfloor}$ (89).
--
--   Differences from the source:
--   - encoding: Majorana indices 1, …, 2n; n modes as n qubits → Fin (2n) (0-based) with the published FermiCap.Gaussian.majorana; basis Fin n → Fin 2; reason: index shift and relabelling
--   - encoding: P_n = |η_r⟩⟨η_r| ⊗ |GHZ_4⟩⟨GHZ_4|^{⊗(m−1)} (88) → seedProj n = proj (seedVec n), amplitude 2^{−m/2} on the strings constant on each block; reason: the same vector written in the computational basis
-- source:
--   arXiv:2606.27105v1, Eq. (89), Section VII B, p. 13

import Mathlib
import Definitions.hex_1d.hex_33.Def_WitnessExpansion_Fermion

set_option autoImplicit false

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped ComplexOrder Kronecker

noncomputable section

namespace WitnessExpansion

open FermiCap.Gaussian


/-- **Eq. (89)** (convex Gaussian fidelity bound for `P_n`), arXiv:2606.27105v1, Section VII B,
p. 13 (proved in Appendix F 2, (F38)). For `n ≥ 4`, every convex Gaussian state `σ ∈ Conv(G_n)`
satisfies `Tr(σP_n) ≤ 2^{−⌊n/4⌋}`. -/
theorem eq_89 (n : ℕ) (hn : 4 ≤ n) :
    ∀ σ ∈ convGauss n, (σ * seedProj n).trace.re ≤ ((2 : ℝ) ^ (n / 4))⁻¹ := by sorry

end WitnessExpansion
