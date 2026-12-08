-- Prove2me | solution 3 for PebblingLean.Hypercube.PaperParameters.splitM_core_nonneg_of_K_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:49:03.755407+00:00
-- url     : https://prove2.me/submissions/742608fc-931c-49a5-a274-78b3c2e26656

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
  try intros
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | nlinarith
  | (simp_all; first | positivity | linarith | omega | norm_num | nlinarith)
  | grind
