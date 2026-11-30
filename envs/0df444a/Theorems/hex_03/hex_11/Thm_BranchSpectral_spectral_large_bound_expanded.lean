-- Prove2me | Theorems.hex_03.hex_11.Thm_BranchSpectral_spectral_large_bound_expanded
-- name    : BranchSpectral.spectral_large_bound_expanded
-- status  : Proved
-- author  : @bueno_ricardo
-- created : 2026-11-16T06:39:49.894201+00:00
-- url     : https://prove2.me/theorems/03118032-3585-490f-baa8-aeee92652e94
-- title:
--   Fixed-cutoff spectral lower bound
-- statement:
--   Let γⱼ>0 and |εⱼ|≤1/2 be real sequences indexed by ℕ. Assume εⱼ=0 whenever γⱼ≤1000; an index a satisfies γₐ≤100; for every t>0 the Gaussian series ∑ⱼexp(-γⱼ²t) is summable; and for every t>0,L≥10 its strict tail satisfies ∑_{γⱼ>L}exp(-γⱼ²t)≤(L²+1/t)exp(-L²t). Define
--   $$K(t)=\sum_j e^{-(\gamma_j^2-\varepsilon_j^2)t}\cos(2\varepsilon_j\gamma_jt).$$
--   For t>0,
--   $$K(t)\ge e^{-10000t}\left[1-(10^6+t^{-1})e^{-(10^6-10000-1/4)t}\right].$$
--   Scope: the explicit hypotheses of this theorem only. No proof of RH or of higher tower-diagonal positivity is claimed.
-- source:
--   Desenvolvimento RH — Ricardo Marangoni Brandão Bueno. Conditional Branch 2/3 certificate, 16 Nov 2026. No claim of novelty.

import Mathlib
open MeasureTheory Set Filter Topology

theorem BranchSpectral.spectral_large_bound_expanded (gamma eps : ℕ → ℝ)
    (gamma_pos : ∀ j, 0 < gamma j)
    (strip : ∀ j, |eps j| ≤ 1/2)
    (verified : ∀ j, gamma j ≤ 1000 → eps j = 0)
    (anchor : ℕ) (anchor_low : gamma anchor ≤ 100)
    (gauss_sum : ∀ t > 0, Summable (fun j => Real.exp (-(gamma j)^2*t)))
    (gauss_tail : ∀ t > 0, ∀ L ≥ 10,
      (∑' j, if L < gamma j then Real.exp (-(gamma j)^2*t) else 0) ≤
      (L^2+t⁻¹)*Real.exp (-L^2*t)) (t : ℝ) (ht : 0 < t) :
    Real.exp (-10000*t)*(1-((1000000+(t)⁻¹)*Real.exp (-(1000000-10000-1/4)*(t)))) ≤ (∑' j, Real.exp (-(((gamma) j)^2-((eps) j)^2)*(t))*Real.cos (2*((eps) j)*((gamma) j)*(t))) := by sorry
