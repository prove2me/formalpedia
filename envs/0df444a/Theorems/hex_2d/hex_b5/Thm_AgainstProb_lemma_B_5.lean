-- Prove2me | Theorems.hex_2d.hex_b5.Thm_AgainstProb_lemma_B_5
-- name    : AgainstProb.lemma_B_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:32:03.451681+00:00
-- url     : https://prove2.me/theorems/2db541fb-5121-571f-9bf3-0dd42ed2479b
-- title:
--   Lemma B.5 — the Haar average of D^ρ_ψ is at most 2^{−log d − H_min(ρ)/2}
-- statement:
--   Let $d\in\mathbb N$, $\rho$ a density matrix on $\mathbb C^d$ and $|\psi\rangle$ a unit vector. $D^\rho_\psi$ is integrable for the Haar probability measure on $U(d)$, and
--   $$\langle D^\rho_\psi\rangle=\int D^\rho_\psi(U)\,dU\le2^{-\log d-\frac12H_{\min}(\rho)}\quad\text{(B.20)}$$
--   with $\log=\log_2$.
--
--   Differences from the source:
--   - reading: |ψ⟩ ∈ H → ψ a unit vector (IsUnitVec ψ); reason: the proof needs ‖ψ‖ = 1 ((B.12)-(B.13): cos θ = |⟨ψ|U|ψ⟩|, unit |ψ̄⟩ ⊥ |ψ⟩; (B.21): τ = (1/d)|ψ⟩⟨ψ|); D^ρ_ψ scales with ‖ψ‖², so the bound fails for non-unit ψ (excluded case); in Theorem 6 it is applied to eigenvectors |ψ_j⟩
--   - encoding: H a d-dimensional Hilbert space, U(H), ρ ∈ D(H), 2^{−H_min(ρ)}, the 2-norm → ℂ^d (Fin d → ℂ), Matrix.unitaryGroup (Fin d) ℂ, ρ positive semidefinite of trace 1, λ_max(ρ) = sup_{‖x‖=1} Re⟨x,ρx⟩ with H_min = −log₂ λ_max, and the Frobenius norm; reason: unitary equivalence with ℂ^d; ρ ≤ 2^{−H_min(ρ)}1 is the definition used on p. 22; ‖X‖₂ = (tr X†X)^{1/2} as in (B.18)
--   - encoding: the average over U chosen according to the Haar measure → Bochner integral for the normalized Haar measure haarU d, together with integrability of D^ρ_ψ; reason: D^ρ_ψ is continuous on the compact group U(d), hence integrable; the conjunct rules out the junk value 0 of a non-integrable integral
-- source:
--   arXiv:2601.18872v2, Lemma B.5, p. 23

import Mathlib
import Definitions.hex_16.hex_f8.Def_AgainstProb_Haar

open MeasureTheory

namespace AgainstProb

/-- Lemma B.5 (arXiv:2601.18872v2, p. 23): the Haar average of `D^ρ_ψ` satisfies
`∫ D^ρ_ψ(U) dU ≤ 2^{−log d − H_min(ρ)/2}` (B.20) (`D^ρ_ψ` is Haar integrable). -/
theorem lemma_B_5 (d : ℕ) (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : IsDensityMatrix ρ)
    (ψ : Fin d → ℂ) (hψ : IsUnitVec ψ) :
    MeasureTheory.Integrable (Dfun ρ ψ) (haarU d) ∧
      ∫ U, Dfun ρ ψ U ∂(haarU d) ≤ (2 : ℝ) ^ (-Real.logb 2 d - Hmin ρ / 2) := by sorry

end AgainstProb
