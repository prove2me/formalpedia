-- Prove2me | Theorems.hex_04.hex_64.Thm_AdessoEoF_eq_S68
-- name    : AdessoEoF.eq_S68
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:13:42.900484+00:00
-- url     : https://prove2.me/theorems/046477b1-72df-52b7-bd15-723663fa8943
-- title:
--   Eq. (S68) — the canonical noise leaves $\mathrm{Tr}(\rho_{V'}\hat D_t)=d_t(q)$
-- statement:
--   Let $0\le q<1$, $0<t\le1$, $u,v\ge0$, and let $\rho_{V'}$ be the centered two-mode Gaussian state with covariance matrix $V'=V_q+N_{t,u,v}$. Then
--
--   $$
--   \mathrm{Tr}(\rho_{V'}\hat D_t)=d_t(q).
--   $$
--
--   The added noise contributes neither to $\langle X_t^2\rangle$ nor to $\langle P_t^2\rangle$.
--
--   Differences from the source:
--   - encoding: a Gaussian state: Gaussian characteristic (Wigner) function with first moments $d$ and covariance $V$ → a density matrix with finite photon-number moments of all orders whose every quadrature $\ell^{\mathsf T}R$ has the moments of $N(\ell^{\mathsf T}d,\ell^{\mathsf T}V\ell)$; reason: a state is Gaussian iff all quadrature distributions are normal (restriction of the characteristic function to rays); normal laws are moment-determinate
--   - generalization: the canonical-form parameters, with $q\le t$ → every $0\le q<1$ and $0<t\le1$; reason: the computation on p. 11 does not use $q\le t$; it specializes to the canonical form
-- source:
--   G. Adesso, Optimality of Gaussian Entanglement of Formation, arXiv:2608.01909v3, p. 11, Eq. (S68)

import Mathlib
import Definitions.hex_e5.hex_85.Def_AdessoEoF_Scalars
import Definitions.hex_4b.hex_7a.Def_AdessoEoF_Gaussian

open scoped ENNReal

namespace AdessoEoF

/-- **The canonical noise leaves the EPR expectation unchanged, Eq. (S68).**
arXiv:2608.01909v3, p. 11. For `0 ≤ q < 1`, `0 < t ≤ 1` and `u, v ≥ 0`, the centered two-mode
Gaussian state `ρ_{V′}` with covariance matrix `V′ = V_q + N_{t,u,v}` satisfies
`Tr(ρ_{V′} D̂_t) = d_t(q)`. -/
theorem eq_S68 (q t u v : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (ρ : TwoModeIdx → TwoModeIdx → ℂ)
    (hρ : IsGaussian2 ρ 0 (Vq q + Nnoise t u v)) :
    eprTrace false t () () ρ = ENNReal.ofReal (dt t q) := by sorry

end AdessoEoF
