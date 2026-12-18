-- Prove2me | Theorems.hex_0e.hex_2d.Thm_TriangleMagic_theorem_6
-- name    : TriangleMagic.theorem_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:30:11.250871+00:00
-- url     : https://prove2.me/theorems/0e2d4157-239f-5349-9526-066910ea2365
-- title:
--   Theorem 6: post-selection on $B$ after a unitary cannot raise the purity of $A$ above $1/(d_A-c)$ for states of purity $1/(d-c)$, and this value is attained
-- statement:
--   **Theorem 6.** Let $d_A,d_B\ge1$, $d=d_Ad_B$ and $c\in\mathbb R$ with $0\le c\le d_A-1$.
--   (a) For every bipartite state $\rho_{AB}$ with purity $\frac1{d-c}$, every unitary $U$ on $AB$ and every measurement outcome on $B$ with effect $0\le E\le I_B$ and nonzero probability $p=\mathrm{Tr}\big((I_A\otimes E)U\rho_{AB}U^\dagger\big)>0$, the post-selected reduced state $\sigma_A=\mathrm{Tr}_B\big((I_A\otimes E)U\rho_{AB}U^\dagger\big)/p$ has purity $\mathrm{Tr}\sigma_A^2\le\frac1{d_A-c}$.
--   (b) The value is attained: some state $\rho_{AB}$ of purity $\frac1{d-c}$, unitary $U$ and effect $E$ as in (a) give $\mathrm{Tr}\sigma_A^2=\frac1{d_A-c}$. Hence the maximal purity of the reduced state is $\frac1{d_A-c}$.
--
--   Differences from the source:
--   - reading: "the maximal purity of the reduced density matrix on subsystem A is $1/(d_A-c)$" → (a) the upper bound for every state of purity $1/(d-c)$, every unitary and every post-selected outcome, and (b) attainment by some state, unitary and outcome; reason: Appendix D proves the bound and the equality case $q=(d_A-c)/(d-c)$; the per-state reading (for each $\rho$ the maximum equals $1/(d_A-c)$) is false: $d_A=d_B=2$, $c=1$, spectrum $(1/2,1/6,1/6,1/6)$ has purity $1/3$ but no compression to a 2-dimensional subspace is pure
--   - reading: "arbitrary measurement and post-selection performed on $B$" → any effect $0\le E\le I_B$ (a POVM element) with nonzero probability; post-selected state $\mathrm{Tr}_B((I\otimes E)U\rho U^\dagger)/p$; reason: an arbitrary measurement outcome is a POVM effect; the proof reduces to rank-one projectors (D1) because other outcomes give mixtures of them
--   - encoding: $d_A$, $d_B$ dimensions and constant $c$ → $d_A,d_B\in\mathbb N$ with $d_A,d_B\ge1$, $c\in\mathbb R$; systems $\mathbb C^{d_A}\otimes\mathbb C^{d_B}$ indexed by `Fin dA × Fin dB`; reason: Lean convention
--   - encoding: the traces $\mathrm{Tr}(AB)$ of products of Hermitian operators ($\mathrm{Tr}(\rho\psi)$, $\mathrm{Tr}(\psi_i\psi_j)$, $\mathrm{Tr}\rho^2$, $\mathrm{Tr}(W\rho)$) → their real parts `ovl A B = Re Tr(A B)` (`purity ρ = ovl ρ ρ`); reason: these traces are real, so taking the real part changes no instance
-- source:
--   Liu, Haug, Ye, Liu, Roth, arXiv:2512.16777v2, Theorem 6, p. 4

import Mathlib
import Definitions.hex_56.hex_be.Def_TriangleMagic_Basic

set_option autoImplicit false

open scoped Kronecker ComplexOrder

open QThermalClassical.Supplement

namespace TriangleMagic

/-- **Theorem 6** (arXiv:2512.16777v2, p. 4; Appendix D, p. 14). Let `d = d_A d_B` and
`0 ≤ c ≤ d_A − 1`. (a) For every bipartite state `ρ_AB` of purity `1/(d − c)`, every unitary `U` on
`AB` and every measurement outcome on `B` (effect `0 ≤ E ≤ I`) of nonzero probability, the
post-selected reduced state on `A` has purity at most `1/(d_A − c)`. (b) The value `1/(d_A − c)`
is attained: it is the maximal purity. -/
theorem theorem_6 (dA dB : ℕ) (hA : 1 ≤ dA) (hB : 1 ≤ dB) (c : ℝ) (hc0 : 0 ≤ c)
    (hc1 : c ≤ (dA : ℝ) - 1) :
    (∀ ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ, IsDensity ρ →
      purity ρ = 1 / ((dA : ℝ) * dB - c) →
      ∀ U ∈ Matrix.unitaryGroup (Fin dA × Fin dB) ℂ, ∀ E : Matrix (Fin dB) (Fin dB) ℂ,
        E.PosSemidef → (1 - E).PosSemidef → 0 < (postSelectA U E ρ).trace.re →
        purity (((postSelectA U E ρ).trace)⁻¹ • postSelectA U E ρ) ≤ 1 / ((dA : ℝ) - c)) ∧
    (∃ ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ, IsDensity ρ ∧
      purity ρ = 1 / ((dA : ℝ) * dB - c) ∧
      ∃ U ∈ Matrix.unitaryGroup (Fin dA × Fin dB) ℂ, ∃ E : Matrix (Fin dB) (Fin dB) ℂ,
        E.PosSemidef ∧ (1 - E).PosSemidef ∧ 0 < (postSelectA U E ρ).trace.re ∧
        purity (((postSelectA U E ρ).trace)⁻¹ • postSelectA U E ρ) = 1 / ((dA : ℝ) - c)) := by sorry

end TriangleMagic
