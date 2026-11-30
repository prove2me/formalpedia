-- Prove2me | Theorems.hex_16.hex_cc.Thm_MarkovScattering_ChebyshevChamber_spectralNumerator_normalized_residue
-- name    : MarkovScattering.ChebyshevChamber.spectralNumerator_normalized_residue
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T04:38:15.307145+00:00
-- url     : https://prove2.me/theorems/16cc3fab-a985-5567-ab2c-f7a315b67e95
-- title:
--   Normalized residues of the consecutive Chebyshev chamber numerator
-- statement:
--   Let $d\ge3$ be the consecutive Chebyshev degree, $(a,b)$ the chamber indices, and $P$ the diagonal sine-mode numerator. Write $m=d-1$ and $M=md$. At any angular root $\sin(M\theta_0)=0$, the normalized polar coefficient is $P(\cos(m\theta_0),\cos(d\theta_0))\sin(m\theta_0)\sin(d\theta_0)/(M\cos(M\theta_0))$. In particular its value is zero where either individual sine vanishes.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/0a613ca9ffe9ac5353c9338115bc09c7c380f6f1/MarkovScattering/ChebyshevChamberResidue.lean#L128-L153

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial
import Definitions.hex_cb.hex_c5.Def_MarkovScattering_ChebyshevChamberResidue
import Definitions.hex_4c.hex_c8.Def_MarkovScattering_ChebyshevChamberCoefficients

open Filter Topology Polynomial Polynomial.Chebyshev Real MarkovScattering.ChebyshevChamber

theorem MarkovScattering.ChebyshevChamber.spectralNumerator_normalized_residue (d a b : ℤ) (hd : 3 ≤ d)
    (θ₀ : ℝ) (hcut : sin ((((d - 1 : ℤ) : ℝ) * (d : ℝ)) * θ₀) = 0) :
    Tendsto (fun θ => (θ - θ₀) * normalizedAngleDensity d (spectralNumerator d a b) θ)
      (𝓝[≠] θ₀)
      (𝓝 ((spectralNumerator d a b (cos (((d - 1 : ℤ) : ℝ) * θ₀)) (cos ((d : ℝ) * θ₀)) *
          sin (((d - 1 : ℤ) : ℝ) * θ₀) * sin ((d : ℝ) * θ₀)) /
        ((((d - 1 : ℤ) : ℝ) * (d : ℝ)) * cos ((((d - 1 : ℤ) : ℝ) * (d : ℝ)) * θ₀)))) := by sorry
