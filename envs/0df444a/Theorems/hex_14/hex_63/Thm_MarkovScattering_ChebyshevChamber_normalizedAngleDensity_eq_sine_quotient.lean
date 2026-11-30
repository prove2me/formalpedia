-- Prove2me | Theorems.hex_14.hex_63.Thm_MarkovScattering_ChebyshevChamber_normalizedAngleDensity_eq_sine_quotient
-- name    : MarkovScattering.ChebyshevChamber.normalizedAngleDensity_eq_sine_quotient
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T04:36:45.491004+00:00
-- url     : https://prove2.me/theorems/1463522b-7594-4fed-ae59-574edf543b72
-- title:
--   The Chebyshev normalization density is a single sine quotient
-- statement:
--   For integer degree $d\ne1$, set $m=d-1$, $M=md$, $x(\theta)=\cos(m\theta)$ and $y(\theta)=\cos(d\theta)$. Given a scalar numerator $P(x,y)$, take the angular density of the right residue of $P/(T_d(x)-T_m(y))\,dx\wedge dy$, namely $P(x(\theta),y(\theta))x'(\theta)/(-T'_m(y(\theta)))$. Wherever $\sin(d\theta)\ne0$, this is $P(x(\theta),y(\theta))\sin(m\theta)\sin(d\theta)/\sin(M\theta)$ using Lean's totalized division at zero denominators.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/0a613ca9ffe9ac5353c9338115bc09c7c380f6f1/MarkovScattering/ChebyshevChamberResidue.lean#L28-L70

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

open Filter Topology Polynomial Polynomial.Chebyshev Real MarkovScattering.ChebyshevChamber

theorem MarkovScattering.ChebyshevChamber.normalizedAngleDensity_eq_sine_quotient (d : ℤ) (hd : d ≠ 1)
    (P : ℝ → ℝ → ℝ) (θ : ℝ) (hsin : sin ((d : ℝ) * θ) ≠ 0) :
    normalizedAngleDensity d P θ =
      (P (cos (((d - 1 : ℤ) : ℝ) * θ)) (cos ((d : ℝ) * θ)) *
        sin (((d - 1 : ℤ) : ℝ) * θ) * sin ((d : ℝ) * θ)) /
      sin ((((d - 1 : ℤ) : ℝ) * (d : ℝ)) * θ) := by sorry
