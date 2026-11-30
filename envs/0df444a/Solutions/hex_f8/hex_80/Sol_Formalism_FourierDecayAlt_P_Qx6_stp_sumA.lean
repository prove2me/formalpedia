-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.stp_sumA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:41:58.270417+00:00
-- url     : https://prove2.me/submissions/4a9d4393-c285-4c48-8565-ee4c5481b31d

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
noncomputable section
open Matrix Finset Filter Topology
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
variable {B : Type*} [Ring B] [Algebra ℂ B] {m : ℕ}
namespace Formalism.FourierDecayAlt.P.Qx6
theorem _root_.solution (A X : B) (ε : Fin m → Fin m → ℂ) (s : Fin m → Fin m → ℂ) (y : Fin m → Fin m → B) (M : Fin m → Fin m → B) :
    (∑ w, ∑ x, ε w x • (A * y w x * M w x * X * (s w x • (1 : B)))) =
      A * (∑ w, ∑ x, (ε w x * s w x) • (y w x * M w x)) * X := by
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, mul_one, smul_smul, mul_assoc]
end Formalism.FourierDecayAlt.P.Qx6
