-- Prove2me | Theorems.hex_2c.hex_36.Thm_AdessoEoF_eq_23
-- name    : AdessoEoF.eq_23
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:14:43.998514+00:00
-- url     : https://prove2.me/theorems/2c36704f-3d77-5963-83d3-ddd23dd2b7f8
-- title:
--   Eq. (23) — $E_F(\rho)\ge E_C(\rho)\ge E_F^G(V)$ for every two-mode state
-- statement:
--   1. For every finite-energy two-mode state $\rho$, Gaussian or not, with covariance matrix $V$:
--   $$
--   E_F(\rho)\ge E_C(\rho)\ge E_F^G(V).
--   $$
--   2. For every physical two-mode covariance matrix $V$ (Eq. (S114)):
--   $$
--   \inf_{\rho:\,\mathrm{Cov}(\rho)=V}E_F(\rho)=\inf_{\rho:\,\mathrm{Cov}(\rho)=V}E_C(\rho)=E_F^G(V),
--   $$
--   the infima over finite-energy two-mode states.
--
--   No two-mode state is less entangled than the Gaussian state with the same covariance matrix.
--
--   Differences from the source:
--   - reading: $E_F$ as the infimum over pure-state decompositions $\rho=\sum_j p_j|\psi_j\rangle\langle\psi_j|$ (Eq. (1)); Sec. S2 also mentions decompositions by probability measures → infimum over countable decompositions (indexed by $\mathbb N$, components arbitrary unit vectors), valued in $[0,\infty]$; reason: Eq. (1) is the definition the paper states; finite ensembles are padded with zero weights
--   - reading: $E_F^G(V)$: the convex roof restricted to Gaussian pure ensembles → the covariance form $\inf\{g(\sqrt{\det\gamma_{p,A}}-\tfrac12):\gamma_p\text{ pure},\gamma_p\le V\}$ of Ref. [15], valued in $[0,\infty]$; reason: this is the characterization of Ref. [15] that the paper itself uses in Eq. (17)
--   - reading: $E_C(\rho)=\lim_mE_F(\rho^{\otimes m})/m$ → $\limsup_m$ in the upper bound $E_F\ge E_C$, $\liminf_m$ in the lower bound and in (S114); reason: the limit is not assumed to exist; these are the strongest forms
-- source:
--   G. Adesso, Optimality of Gaussian Entanglement of Formation, arXiv:2608.01909v3, p. 4, Eq. (23); p. 17, Eqs. (S113)-(S114)

import Mathlib
import Definitions.hex_e7.hex_74.Def_AdessoEoF_Fock
import Definitions.hex_4b.hex_7a.Def_AdessoEoF_Gaussian

open scoped ENNReal

namespace AdessoEoF

/-- **No two-mode state is less entangled than its Gaussian counterpart, Eq. (23), (S113),
(S114).** arXiv:2608.01909v3, p. 4 and p. 17.
1. For every finite-energy two-mode state `ρ` (Gaussian or not) with covariance matrix `V`:
   `E_F(ρ) ≥ E_C(ρ) ≥ E_F^G(V)`, with `E_C(ρ) = lim_m E_F(ρ^{⊗m})/m` read as
   `limsup_m E_F(ρ^{⊗m})/m` in the upper bound and `liminf_m E_F(ρ^{⊗m})/m` in the lower bound.
2. For every physical two-mode covariance matrix `V`:
   `inf_{ρ : Cov(ρ) = V} E_F(ρ) = inf_{ρ : Cov(ρ) = V} E_C(ρ) = E_F^G(V)`, the infima over
   finite-energy two-mode states. -/
theorem eq_23 :
    (∀ ρ : TwoModeIdx → TwoModeIdx → ℂ, IsDensity ρ → energyMat ρ < ⊤ →
      ECsup ρ ≤ EF ρ ∧ EFG2 (covOf (Rpair () ()) ρ) ≤ ECinf ρ) ∧
    (∀ V : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ, IsPhysicalCM Ω2 V →
      (⨅ (ρ : TwoModeIdx → TwoModeIdx → ℂ)
          (_ : IsDensity ρ ∧ energyMat ρ < ⊤ ∧ covOf (Rpair () ()) ρ = V), EF ρ) = EFG2 V ∧
      (⨅ (ρ : TwoModeIdx → TwoModeIdx → ℂ)
          (_ : IsDensity ρ ∧ energyMat ρ < ⊤ ∧ covOf (Rpair () ()) ρ = V), ECinf ρ) = EFG2 V) := by sorry

end AdessoEoF
