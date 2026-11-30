-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.radial_operators
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-25T03:46:39.095023+00:00
-- url     : https://prove2.me/submissions/668d3240-2300-4fc3-9332-67c74fbaf6c6

import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_26.hex_27.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_QuantumDetHighestWeightHolds
import Definitions.hex_7e.hex_10.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ShiftedGeneratorEqIteSmulAdd
import Definitions.hex_e2.hex_b9.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ComplexifiedDerivativeCommutator
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Theorems.hex_a2.hex_82.Thm_Formalism_FourierDecayAlt_P_Qx5_fn_ind
import Theorems.hex_5f.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx5_place_alt_alt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset MeasureTheory
open scoped ContDiff InnerProductSpace
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.Q.RadOps := by
  intro Wp Wq _ _ _ _ _ _ P z z' π π' hP Φ hΦ
  refine ⟨fun l j => ⟨Qx5.crd_mem l j hΦ, fun Ψ hΨ s => Qx5.crd_lin l j hΦ hΨ s⟩, fun j => ?_⟩
  rw [Qx5.fn_ind j hΦ]
  exact Qx5.fn_mem (Qx5.place_alt_alt hP) j hΦ
end Formalism.FourierDecayAlt.P
