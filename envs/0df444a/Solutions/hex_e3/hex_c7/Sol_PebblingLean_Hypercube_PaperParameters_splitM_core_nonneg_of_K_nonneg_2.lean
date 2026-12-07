-- Prove2me | solution 2 for PebblingLean.Hypercube.PaperParameters.splitM_core_nonneg_of_K_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:02:45.4908+00:00
-- url     : https://prove2.me/submissions/5b0e4d30-5655-41a5-befd-16f22f000e5a

module
public import Definitions.hex_fe.hex_01.Def_LeanPool_PebblingLean_UpperBoundLoss
public import Definitions.hex_3c.hex_8b.Def_LeanPool_PebblingLean_LowerBound
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Definitions.hex_98.hex_48.Def_LeanPool_PebblingLean_UpperBoundParameters
set_option autoImplicit true
@[expose] public section
public section
open PebblingLean
open PebblingLean.Hypercube
open PebblingLean.Hypercube.PaperParameters
theorem solution {K : ℝ} {n : ℕ}
    (hK : 0 ≤ K) :
    0 ≤ K * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by 
  first | positivity | exact abs_nonneg _ | exact norm_nonneg _ | exact sq_nonneg _ | exact Real.sqrt_nonneg _ | exact Finset.sum_nonneg (fun _ _ => by positivity) | exact tsum_nonneg (fun _ => by positivity)
