-- Prove2me | Theorems.hex_39.hex_81.Thm_PebblingLean_Hypercube_exists_goodCenterSample_of_optimized_chord_annulusMean_inv_two
-- name    : PebblingLean.Hypercube.exists_goodCenterSample_of_optimized_chord_annulusMean_inv_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T05:52:41.115525+00:00
-- url     : https://prove2.me/theorems/39811a03-e6a4-4716-bcc3-0a2b3d3939e2
-- title:
--   Hypercube: exists good Center Sample of optimized chord annulus Mean inv two
-- statement:
--   Optimized chord Chernoff finish with the standard fixed-target failure
--   budget `2^-(n+1)`, which is strong enough for the union bound over `Q_n`.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/PebblingLean/UpperBoundProbability.lean#L1870-L1886
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/PebblingLean/UpperBoundProbability.lean#L1870-L1886

module
public import Definitions.hex_77.hex_2b.Def_LeanPool_PebblingLean_Concentration
public import Definitions.hex_c7.hex_2e.Def_LeanPool_PebblingLean_UpperBoundDelivery
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Tactic.Positivity.Finset
public import Definitions.hex_de.hex_b6.Def_LeanPool_PebblingLean_UpperBoundProbability
set_option autoImplicit true
@[expose] public section
public section
open PebblingLean
open PebblingLean.Hypercube
open Pebbling
open FiniteProbability

theorem PebblingLean.Hypercube.exists_goodCenterSample_of_optimized_chord_annulusMean_inv_two
    {n N rIn rOut T : ℕ} {gap : ℝ}
    (hgap_pos : 0 < gap)
    (hmu_pos : 0 < (N : ℝ) * (annulusMean n rIn rOut : ℝ))
    (hmean : (T : ℝ) + gap ≤ (N : ℝ) * (annulusMean n rIn rOut : ℝ))
    (hexp :
      Real.exp
        (-(gap ^ 2 /
          (4 * (2 ^ (rOut - rIn) : ℝ) *
            ((N : ℝ) * (annulusMean n rIn rOut : ℝ))))) ≤
        (((1 : ℚ) / (2 ^ (n + 1) : ℚ) : ℚ) : ℝ)) :
    ∃ sample : CenterSample n N,
      IsGoodCenterList n rIn rOut T sample.toList := by sorry
