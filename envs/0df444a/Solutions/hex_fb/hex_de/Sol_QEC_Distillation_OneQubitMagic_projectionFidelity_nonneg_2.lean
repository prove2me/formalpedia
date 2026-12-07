-- Prove2me | solution 2 for QEC.Distillation.OneQubitMagic.projectionFidelity_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:02:48.180836+00:00
-- url     : https://prove2.me/submissions/50c83611-8e0d-4374-bebf-5c5529b2f370

import Definitions.hex_fa.hex_4b.Def_QEC_Distillation_Universality_OneQubitClifford
import Definitions.hex_a9.hex_c5.Def_QEC_Distillation_Universality_OneQubitMagicState
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.OneQubitMagic
open Semantics Semantics.Qubit
theorem solution
    (P : Operator QubitSpace) (rho : DensityOperator QubitSpace) :
    0 ≤ projectionFidelity P rho := by 
  first | positivity | exact abs_nonneg _ | exact norm_nonneg _ | exact sq_nonneg _ | exact Real.sqrt_nonneg _ | exact Finset.sum_nonneg (fun _ _ => by positivity) | exact tsum_nonneg (fun _ => by positivity)
