-- Prove2me | Theorems.hex_0f.hex_6e.Thm_QuantumLTF_Membership_Supplement_qht_modulated_scaled_poisson
-- name    : QuantumLTF.Membership.Supplement.qht_modulated_scaled_poisson
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-06T18:54:16.451242+00:00
-- url     : https://prove2.me/theorems/0f6e0be2-c363-5696-afa6-e8b385738315
-- title:
--   Poisson summation on a scaled and modulated lattice
-- statement:
--   A continuous function sampled at multiples of a positive spacing $h$ has a modulated lattice sum equal to the sum of its Fourier values on the dual lattice, after multiplication of the sampled sum by $h$. The modulation shifts the Fourier indices by the specified frequency. The decay and summability assumptions ensure that Poisson summation applies. This identity expresses the aliases of a centered discrete Fourier transform.
-- source:
--   Fourier sampling for Theorem 5.2 of Krivcenko, Nguyen and de Wolf, arXiv:2609.40331v3

import Mathlib
open MeasureTheory Asymptotics Filter TopologicalSpace
open scoped FourierTransform

theorem QuantumLTF.Membership.Supplement.qht_modulated_scaled_poisson
    (f : ℝ → ℂ) (hf : Continuous f) {h : ℝ} (hh : 0 < h) (s : ℝ)
    (hdec : (fun x : ℝ => Complex.exp ((↑(-2*Real.pi*x*s):ℂ)*Complex.I)*f (h*x))
      =O[cocompact ℝ] (fun x : ℝ => |x|^(-(2:ℝ))))
    (hs : Summable (fun n : ℤ => 𝓕 f (((n:ℝ)+s)/h))) :
    (h:ℂ)*(∑' n : ℤ, Complex.exp ((↑(-2*Real.pi*(n:ℝ)*s):ℂ)*Complex.I)*f (h*n)) =
      ∑' n : ℤ, 𝓕 f (((n:ℝ)+s)/h) := by sorry
