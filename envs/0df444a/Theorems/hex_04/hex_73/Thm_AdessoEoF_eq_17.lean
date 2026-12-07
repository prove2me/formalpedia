-- Prove2me | Theorems.hex_04.hex_73.Thm_AdessoEoF_eq_17
-- name    : AdessoEoF.eq_17
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:14:08.355628+00:00
-- url     : https://prove2.me/theorems/047396a0-9aff-5a44-acdd-1b4c2252e0f2
-- title:
--   Eq. (17) — $E_F(\rho_V)=\min_{\gamma_p\le V}g(\sqrt{\det\gamma_{p,A}}-\tfrac12)$
-- statement:
--   For every two-mode Gaussian state $\rho_V$ the minimum of $g(\sqrt{\det\gamma_{p,A}}-\tfrac12)$ over pure two-mode covariance matrices $\gamma_p\le V$ is attained, and
--
--   $$
--   E_F(\rho_V)=\min_{\gamma_p\le V}g\Big(\sqrt{\det\gamma_{p,A}}-\tfrac12\Big),
--   $$
--
--   where $\gamma_{p,A}$ is the marginal block of mode $A$. The entanglement of formation of a two-mode Gaussian state is a finite-dimensional optimization.
--
--   Differences from the source:
--   - reading: $E_F$ as the infimum over pure-state decompositions $\rho=\sum_j p_j|\psi_j\rangle\langle\psi_j|$ (Eq. (1)); Sec. S2 also mentions decompositions by probability measures → infimum over countable decompositions (indexed by $\mathbb N$, components arbitrary unit vectors), valued in $[0,\infty]$; reason: Eq. (1) is the definition the paper states; finite ensembles are padded with zero weights
--   - encoding: a Gaussian state: Gaussian characteristic (Wigner) function with first moments $d$ and covariance $V$ → a density matrix with finite photon-number moments of all orders whose every quadrature $\ell^{\mathsf T}R$ has the moments of $N(\ell^{\mathsf T}d,\ell^{\mathsf T}V\ell)$; reason: a state is Gaussian iff all quadrature distributions are normal (restriction of the characteristic function to rays); normal laws are moment-determinate
--   - encoding: $\min_{\gamma_p\le V}$ → existence of a pure $\gamma\le V$ attaining the value, which is at most the value of every pure $\gamma'\le V$, and equals $E_F(\rho_V)$; reason: this is the meaning of a minimum
-- source:
--   G. Adesso, Optimality of Gaussian Entanglement of Formation, arXiv:2608.01909v3, p. 3, Eq. (17)

import Mathlib
import Definitions.hex_e5.hex_85.Def_AdessoEoF_Scalars
import Definitions.hex_4b.hex_7a.Def_AdessoEoF_Gaussian

open Matrix

namespace AdessoEoF

/-- **Covariance-matrix formula, Eq. (17).** arXiv:2608.01909v3, p. 3. For every two-mode Gaussian
state `ρ_V`, the minimum of `g(√det γ_{p,A} − 1/2)` over pure two-mode covariance matrices
`γ_p ≤ V` is attained, and `E_F(ρ_V)` equals it:
`E_F(ρ_V) = min_{γ_p ≤ V} g(√det γ_{p,A} − 1/2)`. -/
theorem eq_17 (ρ : TwoModeIdx → TwoModeIdx → ℂ) (d : Fin 2 ⊕ Fin 2 → ℝ)
    (V : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) (hρ : IsGaussian2 ρ d V) :
    ∃ γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ,
      IsPureCM Ω2 γ ∧ (V - γ).PosSemidef ∧
      EF ρ = ENNReal.ofReal (gFun (Real.sqrt γ.toBlocks₁₁.det - 1 / 2)) ∧
      ∀ γ' : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ, IsPureCM Ω2 γ' → (V - γ').PosSemidef →
        gFun (Real.sqrt γ.toBlocks₁₁.det - 1 / 2) ≤ gFun (Real.sqrt γ'.toBlocks₁₁.det - 1 / 2) := by sorry

end AdessoEoF
