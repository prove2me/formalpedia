-- Prove2me | Theorems.hex_23.hex_94.Thm_RegChannelRenyi_lemma_3_13
-- name    : RegChannelRenyi.lemma_3_13
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:15:56.769894+00:00
-- url     : https://prove2.me/theorems/2394f967-5178-54a1-aa95-617929168dea
-- title:
--   Lemma 3.13: 1 − λ^{−1/2}N_{s/2}(T) ≥ ½∫µ_s(t)A^{it}HA^{−it}dt, µ_s a probability density
-- statement:
--   Let $E,F\in\mathrm{CPTP}(A,B)$, $s\in(0,1)$, $R$ a finite reference, $T>0$, $A=F^*_R(T)$, $N_s(T)=A^{-s/2}E^*_R(T^s)A^{-s/2}$, choose $\lambda\ge\|N_s(T)\|_\infty$ and set $H=1-\lambda^{-1}N_s(T)$. Then $t\mapsto\mu_s(t)A^{it}HA^{-it}$ is integrable and $1-\lambda^{-1/2}N_{s/2}(T)\ge\frac12\int_{\mathbb R}\mu_s(t)A^{it}HA^{-it}\,dt$ (106), where $\mu_s(t)=\frac2{s\cosh(2\pi t/s)}$ (107) is a probability density.
--
--   Differences from the source:
--   - encoding: λ ≥ ‖N_s(T)‖_∞ → λ_max(N_s(T)) ≤ λ; reason: N_s(T) is positive semidefinite, so its operator norm is its largest eigenvalue
--   - encoding: Bochner integral of the matrix-valued integrand → entrywise integral; A^{it} = cos(t log A) + i sin(t log A); reason: in finite dimension the Bochner integral is entrywise; A^{it} = exp(it log A)
--   - reading: the printed integral in (106) → integrability of the integrand stated as a conclusion clause; reason: the display presupposes the integral exists; stating it rules out the value 0 that Lean assigns to non-integrable functions
-- source:
--   Schmitt and Sutter, arXiv:2609.29885v1, Lemma 3.13, p. 11

import Mathlib
import Definitions.hex_2c.hex_8d.Def_RegChannelRenyi_Variational

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Filter Topology

noncomputable section

namespace RegChannelRenyi

/-- Lemma 3.13 (arXiv:2609.29885v1, p. 11): for `E, F ∈ CPTP(A,B)`, `s ∈ (0,1)`, `T > 0`,
`A = F*_R(T)`, `N_s(T) = A^{−s/2} E*_R(T^s) A^{−s/2}`, `λ ≥ ‖N_s(T)‖_∞` and `H = 1 − λ^{−1} N_s(T)`:
`1 − λ^{−1/2} N_{s/2}(T) ≥ ½ ∫_ℝ µ_s(t) A^{it} H A^{−it} dt` (106), the integrand being
integrable, and `µ_s(t) = 2/(s cosh(2πt/s))` (107) is a probability density. -/
theorem lemma_3_13 {a b r : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype r] [DecidableEq r] (E F : MatrixMap a b ℂ) (hE : IsCPTP E) (hF : IsCPTP F)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (T : Matrix (r × b) (r × b) ℂ) (hT : T.PosDef)
    (lam : ℝ) (hlam : lamMax (Nop E F s T) ≤ (lam : EReal)) :
    let A := adjointMap (idTensor r F) T
    let H := 1 - ((lam⁻¹ : ℝ) : ℂ) • Nop E F s T
    let f : ℝ → Matrix (r × a) (r × a) ℂ :=
      fun t => ((muDensity s t : ℝ) : ℂ) • (expIt t (mlog A) * H * expIt (-t) (mlog A))
    MatIntegrable f ∧
      ((1 - ((lam ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) • Nop E F (s / 2) T) -
        ((1 / 2 : ℂ) • matIntegral f)).PosSemidef ∧
      IsProbDensity (muDensity s) := by sorry

end RegChannelRenyi
