-- Prove2me | Theorems.hex_1a.hex_a0.Thm_LossyGBS_eq_S26
-- name    : LossyGBS.eq_S26
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:33:30.806662+00:00
-- url     : https://prove2.me/theorems/1aa0fb03-53c4-5a69-a8d8-192a9578bbcd
-- title:
--   Eq. (S26) — $\mathrm{TV}(P,Q_G)\le\min\{1,\Phi_0\max\{1/(a(a-b)^2),A_{r,\eta}/(3-10a)\}\}$ for $b<a<3/10$
-- statement:
--   Let $r>0$, $N\le M$, $V$ an isometry, $0<\eta<1$, $b=\eta/(1-\eta)$, and let $a$ satisfy $b<a<3/10$. With $\Phi_0=\operatorname{Tr}((K_0+bP)K_0^2)$ and $A_{r,\eta}=2C_*/(1/2-\eta d_r)^2$, put
--   $$E_{\rm simple}=\Phi_0\max\Big\{\frac{1}{a(a-b)^2},\frac{A_{r,\eta}}{3-10a}\Big\}.$$
--   Then
--   $$\mathrm{TV}(P_{\eta,V},Q_G)\le\min\{1,E_{\rm simple}\}.$$
--
--   With $a=8/27$ and $\eta\le1/10$ this yields the explicit constant $C_{3,0}(r)$ of Eq. (S28), hence Theorem 2.
--
--   Differences from the source:
--   - encoding: P_{η,V}: PNR law of N squeezed vacua and M − N vacua after uniform loss η and the interferometer V → countLaw (gaussState (I/2 + K₀)): the diagonal of the centered Gaussian density operator on ℓ²(ℕ^M) with covariance I/2 + K₀ (BosonicLearn.IsGaussianState, grouped quadratures, vacuum I/2), selected by choice; reason: Eq. (8): the lossy GBS state is exactly this Gaussian state, and a Gaussian state is determined by its characteristic function, so the choice is unique
--   - encoding: TV(P, Q) = ½ ∑ₙ |P(n) − Q(n)| (a real number) → tvDist P Q = (∑ₙ ofReal |P n − Q n|)/2 in [0, ∞]; reason: same value for probability laws; the extended sum has no summability default that could make it vanish
--   - encoding: Q_G: stop with probability S_K(∞), else invert S_K(t) = ξ for ξ uniform on (S_K(∞), 1), flow, choose i ∝ λ_i, reset → samplerLaw: recursion on the number of clicks, next click at time t in output i with density S_K(t) λ_i(F_t K), then reset; output n after exactly |n| clicks; reason: −d/dt S_K(t) = S_K(t) ∑ᵢ λᵢ(F_t K) because ∑ᵢ Πᵢ = I, so the two descriptions give the same law of the counts
-- source:
--   Youngrong Lim, Classical Simulation of Lossy Gaussian Boson Sampling beyond Square-Root Regime, arXiv:2610.06526v1, Eq. (S26), SM p. 5 (PDF 11); Eqs. (15)–(16), p. 4

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_5b.hex_8f.Def_BosonicLearn_IsGaussianState
import Definitions.hex_78.hex_dd.Def_BosonicLearn_traceDist
import Definitions.hex_ef.hex_4b.Def_LossyGBS_Setup
import Definitions.hex_ce.hex_e1.Def_LossyGBS_Sampler
import Definitions.hex_31.hex_d6.Def_LossyGBS_Reset
import Definitions.hex_28.hex_9d.Def_LossyGBS_Pair
open scoped ENNReal Matrix
open MeasureTheory Filter Topology Asymptotics
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)

namespace LossyGBS

/-- **Eq. (S26)** (arXiv:2610.06526v1, SM p. 5, PDF 11; Eq. (16), p. 4).  Let `r > 0`, `N ≤ M`,
`V` an isometry, `0 < η < 1`, `b = η/(1 − η)` and `b < a < 3/10`.  Then
`TV(P_{η,V}, Q_G) ≤ min{1, Φ₀ max{1/(a(a − b)²), A_{r,η}/(3 − 10a)}}`, `Φ₀ = Tr((K₀ + bP)K₀²)`. -/
theorem eq_S26 (r : ℝ) (hr : 0 < r) (N M : ℕ) (hNM : N ≤ M) (V : Matrix (Fin M) (Fin N) ℂ)
    (hV : IsIsometry V) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) (a : ℝ) (hba : shiftB η < a)
    (ha : a < 3 / 10) :
    tvDist (targetLaw r η V) (QG r η V) ≤
      ENNReal.ofReal (min 1 (phi V (shiftB η) (initialCov r η V) *
        max (1 / (a * (a - shiftB η) ^ 2)) (Arη r η / (3 - 10 * a)))) := by sorry

end LossyGBS
