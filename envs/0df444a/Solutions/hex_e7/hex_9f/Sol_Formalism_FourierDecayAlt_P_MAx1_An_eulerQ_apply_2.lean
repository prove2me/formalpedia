-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.MAx1.An.eulerQ_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:49:09.670018+00:00
-- url     : https://prove2.me/submissions/c6777ff3-c652-4e04-948a-a9d10f57e254

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx1 Formalism.FourierDecayAlt.P.MAx1.An
open Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt
open scoped ComplexConjugate
noncomputable section
variable {r : ℕ} {TT : ℝ}
theorem solution (v : M.Var r) (f : SmQ r TT) (q : Qp r TT) :
    ((eulerQ v f : SmQ r TT) : Qp r TT → ℂ) q = coordE v q.1 * wirt v (ext (f : Qp r TT → ℂ)) q.1 := by 
  rfl
