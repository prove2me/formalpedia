-- Prove2me | solution 1 for DeGiorgi.support_smoothGradNorm_subset_tsupport
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:42:58.462332+00:00
-- url     : https://prove2.me/submissions/e025b5fb-38d4-4526-a214-aca056525d8f

import Definitions.hex_ff.hex_2f.Def_DeGiorgi_Common
import Definitions.hex_b7.hex_19.Def_DeGiorgi_WholeSpaceSobolev
import Definitions.hex_14.hex_4f.Def_DeGiorgi_Poincare
import Theorems.hex_e9.hex_7f.Thm_DeGiorgi_smoothGradNorm_eq_zero_of_notMem_tsupport

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set Function
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution
    {u : E → ℝ} :
    Function.support (smoothGradNorm u) ⊆ tsupport u := by
  refine Function.support_subset_iff'.2 ?_
  intro x hx
  exact smoothGradNorm_eq_zero_of_notMem_tsupport hx
end DeGiorgi
