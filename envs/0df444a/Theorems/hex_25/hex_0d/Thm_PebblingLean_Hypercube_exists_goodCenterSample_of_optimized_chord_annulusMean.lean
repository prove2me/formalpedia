-- Prove2me | Theorems.hex_25.hex_0d.Thm_PebblingLean_Hypercube_exists_goodCenterSample_of_optimized_chord_annulusMean
-- name    : PebblingLean.Hypercube.exists_goodCenterSample_of_optimized_chord_annulusMean
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T05:52:40.203602+00:00
-- url     : https://prove2.me/theorems/250df1b5-0480-48fd-ad2a-792a96b810f1
-- title:
--   Hypercube: exists good Center Sample of optimized chord annulus Mean
-- statement:
--   Probabilistic-method finish from the optimized chord Chernoff estimate,
--   using the target-independent annulus mean.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/PebblingLean/UpperBoundProbability.lean#L1830-L1847
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/PebblingLean/UpperBoundProbability.lean#L1830-L1847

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

theorem PebblingLean.Hypercube.exists_goodCenterSample_of_optimized_chord_annulusMean
    {n N rIn rOut T : ℕ} {gap : ℝ} {eps : ℚ}
    (hgap_pos : 0 < gap)
    (hmu_pos : 0 < (N : ℝ) * (annulusMean n rIn rOut : ℝ))
    (hmean : (T : ℝ) + gap ≤ (N : ℝ) * (annulusMean n rIn rOut : ℝ))
    (hexp :
      Real.exp
        (-(gap ^ 2 /
          (4 * (2 ^ (rOut - rIn) : ℝ) *
            ((N : ℝ) * (annulusMean n rIn rOut : ℝ))))) ≤
        (eps : ℝ))
    (hunion : (Fintype.card (HypercubeVertex n) : ℚ) * eps < 1) :
    ∃ sample : CenterSample n N,
      IsGoodCenterList n rIn rOut T sample.toList := by sorry
