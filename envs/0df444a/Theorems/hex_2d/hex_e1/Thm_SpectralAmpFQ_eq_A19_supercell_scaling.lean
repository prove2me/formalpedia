-- Prove2me | Theorems.hex_2d.hex_e1.Thm_SpectralAmpFQ_eq_A19_supercell_scaling
-- name    : SpectralAmpFQ.eq_A19_supercell_scaling
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:30:42.628768+00:00
-- url     : https://prove2.me/theorems/2de1f264-2877-59d9-b535-fa817364fadd
-- title:
--   Eq. (A19): $\beta_{\mathrm{nuc}}=O(\eta\Delta^{-1})$ for supercells
-- statement:
--   Fix a cubic primitive cell (volume $\Omega>0$, nuclei with nonnegative charges $\zeta_\ell$ at $R_\ell$). There is $C>0$, depending only on this cell, with the following property. Every cubic supercell of $m^3$ copies as in (A17), on an odd grid $n'$ with $\lfloor(n'-1)/m\rfloor=n-1$ for some odd $n$, satisfies
--   $$\beta'_{\mathrm{nuc}}\le C\,\eta'\,\Delta'^{-1},\qquad\eta'=m^3\sum_\ell\zeta_\ell,\quad\Delta'^{-1}=n'/(m^3\Omega)^{1/3}.$$
--   Here $\eta'$ is the number of electrons of the charge-neutral supercell.
--
--   Differences from the source:
--   - reading: βnuc = O(η∆^{-1}) "for supercells" → ∃ C > 0 depending only on the primitive cell (Ω, ζ, R), uniform over the supercell size m and the grids n, n'; reason: the asymptotics is over supercells of a fixed crystal; uniformity in the primitive grid n is included
--   - reading: η ∝ N_c (charge neutrality) → η' = m³ Σ_ℓ ζ_ℓ; reason: the supercell is charge neutral: Z_tot = η
--   - reading: "a supercell of N_c copies of the primitive cell" → a cubic supercell of N_c = m³ copies (m per axis), volume m³Ω, nuclei ζ_ℓ at R_ℓ + Ω^{1/3}t, t ∈ {0,…,m−1}³; reason: the paper assumes cubic cells (Section II.A), so a cubic supercell has m³ copies
--   - reading: supercell grid not specified; (A15) sums over the primitive reciprocal vectors k_ν, ν ∈ G₀ → supercell grid N'^{1/3} = n' odd with ⌊(n' − 1)/m⌋ = n − 1 (Lean: (n' − 1)/m = n − 1 in ℕ); reason: (A15) needs the supercell cutoff to keep exactly the primitive momenta mν, ν ∈ G₀ (same ∆ as in (A18)); this includes n' = m·n for odd m; excluded: supercell grids with another momentum cutoff, for which (A17) fails in general
-- source:
--   arXiv:2607.15358v1, Eq. (A19) (βnuc = O(η∆−1) for supercells, Appendix A), p. 20

import Mathlib
import Definitions.hex_98.hex_14.Def_SpectralAmpFQ_Supercell

set_option autoImplicit false

open scoped Matrix ComplexOrder

noncomputable section

namespace SpectralAmpFQ

/-- Eq. (A19) (arXiv:2607.15358v1, Appendix A, p. 20). For a fixed cubic primitive cell with
nonnegative nuclear charges, `β_nuc = O(η Δ⁻¹)` over all its cubic supercells as in (A17): there
is `C` (depending only on the primitive cell) such that every supercell of `m³` copies, on a grid
`n'` with `⌊(n' - 1)/m⌋ = n - 1`, has `β'_nuc ≤ C η' Δ'⁻¹`, where `η' = m³ Σ_ℓ ζ_ℓ` is its number
of electrons (charge neutrality) and `Δ'⁻¹ = n' / (m³Ω)^{1/3}`. -/
theorem eq_A19_supercell_scaling (Ω : ℝ) (hΩ : 0 < Ω) (L : ℕ) (ζ : Fin L → ℝ)
    (hζ : ∀ ℓ, 0 ≤ ζ ℓ) (R : Fin L → Fin 3 → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n m n' : ℕ), Odd n → Odd n' → 1 ≤ m → (n' - 1) / m = n - 1 →
      betaNuc n' (superVol m Ω) (superCharge (m := m) ζ) (superPos (m := m) Ω R) ≤
        C * ((m : ℝ) ^ 3 * ∑ ℓ, ζ ℓ) * invSpacing n' (superVol m Ω) := by sorry

end SpectralAmpFQ
