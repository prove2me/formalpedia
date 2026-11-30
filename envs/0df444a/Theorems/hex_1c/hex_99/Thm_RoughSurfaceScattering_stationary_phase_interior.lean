-- Prove2me | Theorems.hex_1c.hex_99.Thm_RoughSurfaceScattering_stationary_phase_interior
-- name    : RoughSurfaceScattering.stationary_phase_interior
-- status  : Proved
-- author  : @もち
-- created : 2026-11-27T07:29:52.257421+00:00
-- url     : https://prove2.me/theorems/1c99c1a3-da92-4f52-b2cb-7204e4dace98
-- title:
--   Stationary phase: one interior nondegenerate critical point
-- statement:
--   Let $\varphi,g$ be smooth, $a<c<b$, $\varphi'(t)=0$ on $[a,b]$ only at $t=c$, and $\varphi''(c)<0$. Then
--   $$\sqrt x\int_a^b e^{ix\varphi(t)}g(t)\,dt-\sqrt{\frac{2\pi}{|\varphi''(c)|}}\,g(c)\,e^{i(x\varphi(c)-\pi/4)}\to0\qquad(x\to+\infty).$$
--   *Proof idea.* Localize with a cutoff. Away from $c$, $\varphi'\ne0$, and integration by parts gives $O(x^{-1})$. Near $c$, Morse's lemma changes variables to $\varphi(t)=\varphi(c)-\frac{|\varphi''(c)|}{2}s^2$. The Fresnel integral $\int e^{-ixs^2/2}ds=\sqrt{2\pi/x}\,e^{-i\pi/4}$ then gives the leading term, with remainder $O(x^{-3/2})$.
-- source:
--   Method of stationary phase, one interior nondegenerate critical point (e.g. Stein, Harmonic Analysis, Ch. VIII §1, Prop. 3; Erdélyi, Asymptotic Expansions, §2.9); used for the asymptotics of Bessel's integral (Watson §7.21).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

theorem stationary_phase_interior (φ g : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (a b c : ℝ) (hac : a < c) (hcb : c < b)
    (hcrit : ∀ t ∈ Set.Icc a b, deriv φ t = 0 ↔ t = c) (h2 : deriv (deriv φ) c < 0) :
    Filter.Tendsto (fun x : ℝ => (Real.sqrt x : ℂ) *
        (∫ t in a..b, Complex.exp (Complex.I * (x * φ t)) * (g t : ℂ)) -
        ((Real.sqrt (2 * Real.pi / |deriv (deriv φ) c|) * g c : ℝ) : ℂ) *
          Complex.exp (Complex.I * (x * φ c - Real.pi / 4))) Filter.atTop (nhds 0) := by sorry

end RoughSurfaceScattering
