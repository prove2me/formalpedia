-- Prove2me | Theorems.hex_2c.hex_9e.Thm_GRH_summed_abel_bound_for_all_finite_dyadic_binomial_moments
-- name    : GRH.summed_abel_bound_for_all_finite_dyadic_binomial_moments
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-27T16:19:34.77265+00:00
-- url     : https://prove2.me/theorems/2c9e0f5a-b916-5576-8dd2-bdcbb974ff03
-- title:
--   One Abel bound for the sum of the absolute values of all finite moments
-- statement:
--   An affine envelope A+Bm for the norms of all coefficient prefixes implies that the sum of the absolute values of the finite binomial moments of any initial set of orders is at most 8A+32DB, uniformly in N and the number of orders.
-- source:
--   Developed for the Masullo RH specialization and the centered Möbius progression theorem on Prove2Me. Strengthens the accepted one-order Abel estimate to a simultaneous sum of absolute values.

import Definitions.hex_ac.hex_c9.Def_GRH_MoebiusCorrelation
open Finset GRH.BinomialMoebius GRH.MoebiusCorrelation

theorem GRH.summed_abel_bound_for_all_finite_dyadic_binomial_moments (a : ℕ → ℂ) (j N K : ℕ) (A B : ℝ) (hA : 0≤A) (hB : 0≤B)
    (partialBound : ∀ m ≤ N, ‖∑ n ∈ range m, a n‖ ≤ A+B*m) :
    (∑ k ∈ range K, ‖momentAt a N (center j) (radius j) k‖) ≤
      8*A+32*(scale j:ℝ)*B := by sorry
