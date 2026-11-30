-- Prove2me | Theorems.hex_07.hex_74.Thm_NullConeGravity_ads_finite_energy_band_from_joint_cut
-- name    : NullConeGravity.ads_finite_energy_band_from_joint_cut
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T04:13:10.480945+00:00
-- url     : https://prove2.me/theorems/077462be-e551-5f7a-a401-2ec7fbecd978
-- title:
--   AdS Eq. (5.46) — Finite energy bands from the joint-cut trace limit
-- statement:
--   Assume the centered joint-cut hypotheses of Eq. (5.44), and identify the diagonal of the thermal operator on a Hilbert basis of an energy band with a subfamily of its global thermal weights, each at least $e^{-\beta\Lambda}$. Then the global weights are summable, the band is finite dimensional, and its dimension is at most $e^{\beta\Lambda}\sum_i w_i$. The identification of the diagonal and the finite-band Boltzmann floor are supplied explicitly.
-- source:
--   Chandrasekaran, arXiv:2611.34924v1, Eqs. (5.44)–(5.46). https://arxiv.org/html/2611.34924v1#S5.E46

import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.Algebra.InfiniteSum.Real

open Filter
open scoped BigOperators Topology InnerProductSpace

theorem NullConeGravity.ads_finite_energy_band_from_joint_cut {ι Area J H : Type*} [Fintype Area] [DecidableEq Area]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (w : ι → ℝ) (v : Area → ℝ) (band : Finset Area)
    (nonnegative : ∀ i, 0 ≤ w i) (vNonnegative : ∀ a, 0 ≤ v a)
    (normalization : ∑ a, v a = 1)
    (nontrivial : 0 < (∑ a ∈ band, v a) ∧ (∑ a ∈ band, v a) < 1)
    (jointLimit : Tendsto (fun S : Finset (ι × Area) =>
      ∑ z ∈ S, w z.1 * v z.2 * ((if z.2 ∈ band then 1 else 0) - ∑ a ∈ band, v a))
      atTop (𝓝 (0 : ℝ)))
    (index : J → ι) (indexInj : Function.Injective index) (e : HilbertBasis J ℂ H)
    (β Λ : ℝ) (βpos : 0 < β) (Λnonnegative : 0 ≤ Λ) (T : H →L[ℂ] H)
    (thermalDiagonal : ∀ j, (⟪e j, T (e j)⟫_ℂ).re = w (index j))
    (floor : ∀ j, Real.exp (-(β * Λ)) ≤ w (index j)) :
    Summable w ∧ FiniteDimensional ℂ H ∧
      (Module.finrank ℂ H : ℝ) ≤ Real.exp (β * Λ) * ∑' i, w i := by sorry
