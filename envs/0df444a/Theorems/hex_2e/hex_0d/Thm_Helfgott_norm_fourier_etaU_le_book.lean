-- Prove2me | Theorems.hex_2e.hex_0d.Thm_Helfgott_norm_fourier_etaU_le_book
-- name    : Helfgott.norm_fourier_etaU_le_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-08T14:12:22.864302+00:00
-- url     : https://prove2.me/theorems/2e0d9a57-33ba-5708-99bb-d553ea1f32c2
-- title:
--   $|\hat\eta(t)|\le c_0\,\sqrt{\pi/2}/(2\pi t)^2$ (Fourier transform of $\eta$)
-- statement:
--   ## Fourier transform of $\eta$ (the unscaled smoothing)
--
--   Let $\eta(u)=\int_0^\infty\eta_2(u/w)\varphi(w)\,dw/w$ (Helfgott's smoothing, [H,\ (7.10)]). Its Fourier transform satisfies, for $t\ne0$,
--   $$|\hat\eta(t)|\;\le\;\frac{c_0\,\sqrt{\pi/2}}{(2\pi t)^2},\qquad c_0=31.521,$$
--   where $\hat\eta(t)=\int_{-\infty}^\infty\eta(u)\,e(-tu)\,du$.
--
--   **Role.** This is bound (B.6) applied to $\eta$. It gives the decay of the principal-character main term $M=\hat\eta(-\delta)\,y$: with $|\delta|\ge 600000/(49q)$ (the lower displacement bound from the gap-point structure), one has $|M|\le c_0\sqrt{\pi/2}\,y/(2\pi\delta)^2$, which is the key input to the numerical assembly $\|M\|/\varphi(q)\le0.01125\,y$.
--
--   Released as **Open**. The proof requires a Fubini argument to write $\hat\eta(t)=\int\varphi(w)\hat\eta_2(wt)\,dw$ and then (B.6) $(2\pi s)^2|\hat\eta_2(s)|\le c_0$ pointwise.
--
--   Source: `calr3/ternary-goldbach`, `TernaryGoldbach/MinorArcs/EtaU.lean` theorem `norm_fourier_etaU_le`; `TernaryGoldbach/MinorArcs/InnerSums.lean` ($c_0=31.521$).
-- source:
--   calr3/ternary-goldbach, TernaryGoldbach/MinorArcs/EtaU.lean norm_fourier_etaU_le; InnerSums.lean c_0 = 31.521

import Definitions.hex_d5.hex_b1.Def_Helfgott_etaU
open MeasureTheory FourierTransform
open scoped BigOperators Classical

namespace Helfgott

theorem norm_fourier_etaU_le_book {t : ℝ} (ht : t ≠ 0) :
    ‖𝓕 (fun u => (etaU u : ℂ)) t‖ ≤ 31.521 * (√(Real.pi / (1 / 2)) / 2) / (2 * Real.pi * t) ^ 2 := by sorry

end Helfgott
