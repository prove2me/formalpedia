-- Prove2me | Theorems.hex_3a.hex_d2.Thm_WeilDefect_MarkerStability_marker_lower_iff_scaled_covariance_le
-- name    : WeilDefect.MarkerStability.marker_lower_iff_scaled_covariance_le
-- status  : Proved
-- author  : @waitingintime
-- created : 2026-10-08T14:09:51.995874+00:00
-- url     : https://prove2.me/theorems/3ad289a3-b72a-4775-aee8-bfbcafdeeb64
-- title:
--   Original inverse marker threshold is exactly scaled physical covariance order
-- statement:
--   For any original strictly positive denominator $A$, selected synthesis $N$, and $0<\beta<1$, we prove
--   $$\beta I\le\operatorname{marker}(A,N)\quad\Longleftrightarrow\quad NN^*\le(\beta^{-1}-1)A.$$
--   The accepted marker/cost equivalence identifies a lower marker threshold with selectedCost(A,N)<= (beta inverse minus one) I. Specializing it at one half and using the accepted original half-bound/covariance equivalence gives cost<=I iff NN*<=A. A closed positive-scalar inverse identity proves inverse(c A)=c inverse times inverse(A), using the same native canonical ring inverse and strict positivity. It gives the exact cost scaling. Applying the cost-one equivalence to the positively scaled denominator and rescaling operator order gives the general cost/covariance equivalence. Here beta<1 makes the scale positive. No finite-dimensional surrogate, inverse bound or new operator axiom is assumed.
-- source:
--   monocap-tech/weil native head a1a3c6481eb9bc50bc7e92aa694f6ae530c7e359; unchanged MarkerQuadratic.lean and CanonicalGreenQuadraticEndpoint.lean declarations; explicit native definitional unfoldings only
--
--   Literature/source audit addendum (2026-10-11; COR-15): Exact native software custody, independently verified from retained local Git objects: monocap-tech/weil 97fbba88f251e0511880b2919a7e4af02fce5b9e, WeilDefect/Screening/MarkerQuadratic.lean, SHA256 efba25a3183c76bb6aeff5490c24ac3c8a1f84fd86a898c3c5749420578b7523. Public availability of these historical pins has not been checked; this addendum verifies local source bytes and preserves the original source ancestry.

import Definitions.hex_e5.hex_19.Def_ConnesGreen_RG0_original_actors
import Definitions.hex_95.hex_ef.Def_WeilMarker_regularized_cost
open Complex MeasureTheory ConnesRZ ConnesRZFrontier ConnesGreen WeilDefect WeilDefect.ConnesNative WeilDefect.MarkerStability WeilDefect.WDT13
open scoped BigOperators InnerProductSpace lp ENNReal Classical ComplexOrder Topology
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section

theorem WeilDefect.MarkerStability.marker_lower_iff_scaled_covariance_le
    {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (A : H →L[ℂ] H) (hA : IsStrictlyPositive A) (N : K →L[ℂ] H)
    (β : ℝ) (hβ : 0 < β) (hβ1 : β < 1) :
    β • (1 : K →L[ℂ] K) ≤ marker A N ↔ N ∘L N.adjoint ≤ (β⁻¹ - 1) • A := by sorry
