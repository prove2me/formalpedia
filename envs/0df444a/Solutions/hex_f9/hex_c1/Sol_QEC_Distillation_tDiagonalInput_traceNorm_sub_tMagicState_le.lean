-- Prove2me | solution 1 for QEC.Distillation.tDiagonalInput_traceNorm_sub_tMagicState_le
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T05:35:51.097598+00:00
-- url     : https://prove2.me/submissions/d3c6348b-9ad9-4c6d-a187-fc11ecb702cd

import Definitions.hex_4e.hex_e4.Def_QEC_Distillation_FiveQubitT_Recurrence
import Definitions.hex_5b.hex_56.Def_QEC_Distillation_FifteenQubitH_Threshold
import Definitions.hex_e9.hex_e0.Def_QEC_Distillation_Universality_FiniteRegisterUniversality
import Definitions.hex_b8.hex_51.Def_QEC_Distillation_Universality_GeneratedUniversality
import Definitions.hex_d1.hex_62.Def_QEC_Distillation_Universality_IdealResourceUniversality
import Definitions.hex_ed.hex_ad.Def_QEC_Semantics_Core_OperatorTraceNorm
import Definitions.hex_6f.hex_86.Def_QEC_Semantics_Entropy_MatrixRelative
import Definitions.hex_56.hex_22.Def_QEC_Semantics_Channels_TraceNorm
import Definitions.hex_40.hex_45.Def_QEC_Semantics_Channels_ChoiKraus
import Definitions.hex_92.hex_50.Def_QEC_Semantics_Dynamics_ThermalEncoding
import Definitions.hex_d3.hex_77.Def_QEC_Distillation_MagicStateThreshold_Universality
import Theorems.hex_e2.hex_8d.Thm_QEC_Distillation_BK05T_tDiagonalInput_toOperator
import Theorems.hex_33.hex_98.Thm_QEC_Semantics_traceNorm_smul
import Theorems.hex_2c.hex_4a.Thm_QEC_Semantics_traceNorm_neg
import Theorems.hex_1e.hex_1f.Thm_QEC_Semantics_DensityOperator_traceNorm_eq_one
import Theorems.hex_4f.hex_a5.Thm_QEC_Semantics_traceNorm_add_le
set_option autoImplicit false
noncomputable section
universe u v
open QEC
open QEC.Distillation
open Semantics Semantics.Qubit
open Coding.PauliSymplectic
open OneQubitMagic
open GeneratedUniversality
open FiniteRegisterUniversality
open FiniteRegisterUniversality.FiniteRegisterCircuit
open scoped BigOperators Matrix.Norms.Elementwise
private theorem eqDensityFromOperatorProof
    {rho sigma : DensityOperator QubitSpace}
    (h : rho.toOperator = sigma.toOperator) : rho = sigma := by
  cases rho
  cases sigma
  cases h
  rfl
private theorem pureEndpointMatchesMagicProof : BK05T.tZero = tMagicState := by
  apply eqDensityFromOperatorProof
  change blochProjector (tBlochOfDirection tReference) =
    blochProjector tBloch
  congr 1
  funext axis
  fin_cases axis <;>
    simp [tBlochOfDirection, tReference, tBloch, signedCoordinateValue]
theorem solution
    (epsilon : Real) (hzero : 0 <= epsilon) (hone : epsilon <= 1) :
    traceNorm
      ((BK05T.tDiagonalInput epsilon hzero hone).toOperator -
        tMagicState.toOperator) <= 2 * epsilon := by
  rw [← pureEndpointMatchesMagicProof]
  have hoperator :
      (BK05T.tDiagonalInput epsilon hzero hone).toOperator -
          BK05T.tZero.toOperator =
        (epsilon : Complex) •
          (BK05T.tOne.toOperator - BK05T.tZero.toOperator) := by
    rw [BK05T.tDiagonalInput_toOperator, Fin.sum_univ_two]
    simp only [BK05T.tRawInputBranch, BK05T.tInputWeight, BK05T.tInputComponent]
    module
  rw [hoperator, traceNorm_smul]
  have hendpoint :
      traceNorm (BK05T.tOne.toOperator - BK05T.tZero.toOperator) <= 2 := by
    calc
      traceNorm (BK05T.tOne.toOperator - BK05T.tZero.toOperator) =
          traceNorm (BK05T.tOne.toOperator + -BK05T.tZero.toOperator) := by
            rw [sub_eq_add_neg]
      _ <= traceNorm BK05T.tOne.toOperator +
          traceNorm (-BK05T.tZero.toOperator) := traceNorm_add_le _ _
      _ = 2 := by
        rw [traceNorm_neg, BK05T.tOne.traceNorm_eq_one,
          BK05T.tZero.traceNorm_eq_one]
        norm_num
  calc
    ‖(epsilon : Complex)‖ *
        traceNorm (BK05T.tOne.toOperator - BK05T.tZero.toOperator) =
      epsilon * traceNorm (BK05T.tOne.toOperator - BK05T.tZero.toOperator) := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hzero]
    _ <= epsilon * 2 := mul_le_mul_of_nonneg_left hendpoint hzero
    _ = 2 * epsilon := by ring
