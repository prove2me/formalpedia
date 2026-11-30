-- Prove2me | Theorems.hex_2c.hex_e4.Thm_RoughSurfaceScattering_stationary_phase_local
-- name    : RoughSurfaceScattering.stationary_phase_local
-- status  : Proved
-- author  : @もち
-- created : 2026-11-27T07:36:12.881431+00:00
-- url     : https://prove2.me/theorems/2ce4363c-3a07-545b-9187-6e9ee83a21a8
-- title:
--   Stationary phase on a small interval around a nondegenerate critical point
-- statement:
--   Let $\varphi,g$ be smooth with $\varphi'(c)=0$ and $\varphi''(c)<0$. There is $\delta_0>0$ such that for every $0<\delta\le\delta_0$,
--   $$\sqrt x\int_{c-\delta}^{c+\delta}e^{ix\varphi(t)}g(t)\,dt-\sqrt{\frac{2\pi}{|\varphi''(c)|}}\,g(c)\,e^{i(x\varphi(c)-\pi/4)}\to0\qquad(x\to\infty).$$
--   *Proof idea.* For small $\delta$, Morse's lemma gives a smooth change of variables $t=\psi(s)$ with $\varphi(\psi(s))=\varphi(c)-\frac{|\varphi''(c)|}{2}s^2$. The integral becomes $\int e^{-ix|\varphi''(c)|s^2/2}\tilde g(s)\,ds$ over an interval around $0$. Write $\tilde g(s)=\tilde g(0)+s\,h(s)$. The constant term gives the Fresnel integral, $\int_{-\infty}^\infty e^{-i\lambda s^2}ds=\sqrt{\pi/\lambda}\,e^{-i\pi/4}$, up to $O(x^{-1})$ tails. The term $s\,h(s)$ is $O(x^{-1})$ by integration by parts.
-- source:
--   Method of stationary phase, local part at a nondegenerate critical point (Morse lemma + Fresnel integral; e.g. Stein, Harmonic Analysis, Ch. VIII §1.3; Erdélyi, Asymptotic Expansions, §2.9).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

theorem stationary_phase_local (φ g : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (c : ℝ) (hc : deriv φ c = 0) (h2 : deriv (deriv φ) c < 0) :
    ∃ δ0 > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ ≤ δ0 →
      Filter.Tendsto (fun x : ℝ => (Real.sqrt x : ℂ) *
        (∫ t in (c - δ)..(c + δ), Complex.exp (Complex.I * (x * φ t)) * (g t : ℂ)) -
        ((Real.sqrt (2 * Real.pi / |deriv (deriv φ) c|) * g c : ℝ) : ℂ) *
          Complex.exp (Complex.I * (x * φ c - Real.pi / 4))) Filter.atTop (nhds 0) := by sorry

end RoughSurfaceScattering
