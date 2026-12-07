-- Prove2me | Theorems.hex_0f.hex_8e.Thm_AdessoEoF_eq_16
-- name    : AdessoEoF.eq_16
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:13:55.828063+00:00
-- url     : https://prove2.me/theorems/0f8e1c37-dc02-59b2-bc68-a060c504a791
-- title:
--   Eq. (16) — $E_F(\rho_V)=E_F^G(V)$ for every two-mode Gaussian state
-- statement:
--   For every two-mode Gaussian state $\rho_V$ (any first moments, any covariance matrix $V$, separable or entangled),
--
--   $$
--   E_F(\rho_V)=E_F^G(V).
--   $$
--
--   No ensemble, however non-Gaussian, does better than the Gaussian one. This resolves the two-mode instance of Open Quantum Problem 29.
--
--   Differences from the source:
--   - reading: $E_F$ as the infimum over pure-state decompositions $\rho=\sum_j p_j|\psi_j\rangle\langle\psi_j|$ (Eq. (1)); Sec. S2 also mentions decompositions by probability measures → infimum over countable decompositions (indexed by $\mathbb N$, components arbitrary unit vectors), valued in $[0,\infty]$; reason: Eq. (1) is the definition the paper states; finite ensembles are padded with zero weights
--   - encoding: a Gaussian state: Gaussian characteristic (Wigner) function with first moments $d$ and covariance $V$ → a density matrix with finite photon-number moments of all orders whose every quadrature $\ell^{\mathsf T}R$ has the moments of $N(\ell^{\mathsf T}d,\ell^{\mathsf T}V\ell)$; reason: a state is Gaussian iff all quadrature distributions are normal (restriction of the characteristic function to rays); normal laws are moment-determinate
--   - reading: $E_F^G(V)$: the convex roof restricted to Gaussian pure ensembles → the covariance form $\inf\{g(\sqrt{\det\gamma_{p,A}}-\tfrac12):\gamma_p\text{ pure},\gamma_p\le V\}$ of Ref. [15], valued in $[0,\infty]$; reason: this is the characterization of Ref. [15] that the paper itself uses in Eq. (17)
-- source:
--   G. Adesso, Optimality of Gaussian Entanglement of Formation, arXiv:2608.01909v3, p. 3, Eq. (16)

import Mathlib
import Definitions.hex_4b.hex_7a.Def_AdessoEoF_Gaussian

namespace AdessoEoF

/-- **Gaussian optimality of the entanglement of formation, Eq. (16).** arXiv:2608.01909v3, p. 3.
For every two-mode Gaussian state `ρ_V` (any first moments `d`, any covariance matrix `V`,
separable or entangled), `E_F(ρ_V) = E_F^G(V)`. -/
theorem eq_16 (ρ : TwoModeIdx → TwoModeIdx → ℂ) (d : Fin 2 ⊕ Fin 2 → ℝ)
    (V : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) (hρ : IsGaussian2 ρ d V) :
    EF ρ = EFG2 V := by sorry

end AdessoEoF
