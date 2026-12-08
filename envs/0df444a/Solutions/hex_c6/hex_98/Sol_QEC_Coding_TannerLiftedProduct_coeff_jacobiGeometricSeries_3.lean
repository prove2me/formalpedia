-- Prove2me | solution 3 for QEC.Coding.TannerLiftedProduct.coeff_jacobiGeometricSeries
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:23:27.717168+00:00
-- url     : https://prove2.me/submissions/8c822ad7-f5ae-4bbe-91d7-16b2e3cb4329

import Definitions.hex_7f.hex_ac.Def_QEC_Coding_ExpanderCodes_JacobiThetaProduct
import Mathlib.RingTheory.PowerSeries.WellKnown
import Definitions.hex_fa.hex_7e.Def_QEC_Coding_ExpanderCodes_JacobiLambertSeries
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open Finset PowerSeries
open scoped PowerSeries.WithPiTopology Topology
theorem solution (n : ℕ) :
    PowerSeries.coeff n jacobiGeometricSeries = 1 := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold PowerSeries.coeff; try unfold jacobiGeometricSeries; first | rfl | omega | ring | norm_num | simp_all | grind)
