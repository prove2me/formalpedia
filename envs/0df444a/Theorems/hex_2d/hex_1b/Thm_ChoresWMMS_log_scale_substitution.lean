-- Prove2me | Theorems.hex_2d.hex_1b.Thm_ChoresWMMS_log_scale_substitution
-- name    : ChoresWMMS.log_scale_substitution
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:26:46.322481+00:00
-- url     : https://prove2.me/theorems/2d1bc0fc-a8a8-538b-bce6-3e62e3c9efdc
-- title:
--   Scale substitution for $dt/t$ (equation (14), Lemma 4.7)
-- statement:
--   Scale substitution for the measure $dt/t$ (proof of Lemma 4.7, equation (14)).
--
--   Let $F:\mathbb R\to\mathbb R$ be such that $t\mapsto F(t)/t$ is integrable on every compact interval with positive endpoints, and let $s,\varepsilon,T>0$. Then
--
--   1. the substitution $t\mapsto st$ preserves $dt/t$:
--   $$
--   \int_\varepsilon^T F(st)\,\frac{dt}{t}=\int_{s\varepsilon}^{sT}F(t)\,\frac{dt}{t};
--   $$
--   2. consequently, with oriented integrals,
--   $$
--   \int_\varepsilon^T\big(F(t)-F(st)\big)\frac{dt}{t}=\int_\varepsilon^{s\varepsilon}F(t)\,\frac{dt}{t}-\int_T^{sT}F(t)\,\frac{dt}{t}.
--   $$
--
--   This is the computation behind the logarithmic telescoping identity (14), $\int_0^\infty (F_\rho(t)-F_\rho(st))\,\frac{dt}{t}=P\ln s$. Letting $\varepsilon\downarrow0$ and $T\to\infty$, the first term on the right tends to $P\ln s$ because $F_\rho(t)\to P$ as $t\downarrow0$, and the second vanishes because $F_\rho(t)=0$ eventually.
-- source:
--   Nguyen, Elbassioni, Rothe (arXiv:2610.15520), proof of Lemma 4.7, eq. (14), p. 9: 'For s > 1, integration from ε to T and substitution in the second term give the integral of F_ρ(t)/t over [ε, sε] minus its integral over [T, sT]. The endpoint values give the identity. The case s = 1 is immediate.'

import Mathlib

namespace ChoresWMMS

open MeasureTheory

theorem log_scale_substitution (F : ℝ → ℝ) (s ε T : ℝ) (hs : 0 < s) (hε : 0 < ε) (hT : 0 < T)
    (hint : ∀ a b : ℝ, 0 < a → 0 < b → IntervalIntegrable (fun t => F t / t) volume a b) :
    (∫ t in ε..T, F (s * t) / t) = (∫ t in s * ε..s * T, F t / t) ∧
    (∫ t in ε..T, (F t - F (s * t)) / t) =
      (∫ t in ε..s * ε, F t / t) - ∫ t in T..s * T, F t / t := by sorry

end ChoresWMMS
