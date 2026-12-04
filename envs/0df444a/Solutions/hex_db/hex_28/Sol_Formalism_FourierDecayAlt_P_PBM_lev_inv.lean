-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBM.lev_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:01:39.763435+00:00
-- url     : https://prove2.me/submissions/37a56e70-add9-49fa-999b-0c23c8517c6a

import Definitions.hex_a6.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OuterInt
import Definitions.hex_41.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactCoefficientAppend
import Definitions.hex_db.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CptCoefContSupp
import Definitions.hex_bd.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VecVAppendSingletonEqVecVSliceAt
import Theorems.hex_d0.hex_5f.Thm_Formalism_FourierDecayAlt_P_B2x2_lev_mul
import Theorems.hex_17.hex_f9.Thm_Formalism_FourierDecayAlt_P_B2x2_lev_one
import Theorems.hex_d5.hex_3d.Thm_Formalism_FourierDecayAlt_P_B2x5_lev_mul
import Theorems.hex_bc.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x5_lev_one
import Theorems.hex_c7.hex_c3.Thm_Formalism_FourierDecayAlt_P_B2x9_lev_mul
import Theorems.hex_02.hex_1d.Thm_Formalism_FourierDecayAlt_P_B2x9_lev_one
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_7b.hex_ab.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_lev_mul
import Theorems.hex_49.hex_80.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_lev_one
import Theorems.hex_55.hex_18.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_lev_mul
import Theorems.hex_a6.hex_21.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_lev_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBM
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.PBM
theorem _root_.solution {k R : ℕ} (y : B.Mat k 0) (hy : IsUnit y.det) : ιLev k R 0 y⁻¹ = (ιLev k R 0 y)⁻¹ := by
  refine (Matrix.inv_eq_left_inv ?_).symm
  rw [← Dx2.Tower.lev_mul, Matrix.nonsing_inv_mul _ hy, Dx2.Tower.lev_one]
end Formalism.FourierDecayAlt.P.PBM
