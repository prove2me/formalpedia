-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx3.comm_inv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T15:47:20.581365+00:00
-- url     : https://prove2.me/submissions/0dfacd52-e841-47ba-aaf1-b4b7bd8896c5

import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_f2.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelCoordinatesCommute
import Definitions.hex_d6.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterpolationInverseMatrixSumIdentity
import Theorems.hex_a4.hex_0d.Thm_Formalism_FourierDecayAlt_P_Fr10_comm_inv
import Theorems.hex_00.hex_cc.Thm_Formalism_FourierDecayAlt_P_Fr5_comm_inv
import Theorems.hex_d0.hex_c4.Thm_Formalism_FourierDecayAlt_P_Fr7_comm_inv
import Theorems.hex_63.hex_cf.Thm_Formalism_FourierDecayAlt_P_Fr8_comm_inv
import Theorems.hex_81.hex_8e.Thm_Formalism_FourierDecayAlt_P_Fr9_comm_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open Matrix Finset Polynomial
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx3
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF Formalism.FourierDecayAlt.P.NFx1
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem solution {t u v : Module.End ℂ V} (h : Commute t u) (huv : u * v = 1) (hvu : v * u = 1) : Commute t v := by
--EXTRA--
  show t * v = v * t
  calc t * v = (v * u) * t * v := by rw [hvu, one_mul]
    _ = v * (u * t) * v := by simp only [mul_assoc]
    _ = v * (t * u) * v := by rw [h.eq]
    _ = v * t * (u * v) := by simp only [mul_assoc]
    _ = v * t := by rw [huv, mul_one]

