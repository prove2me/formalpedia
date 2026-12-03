-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.An.cL_Idir
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T09:01:39.764179+00:00
-- url     : https://prove2.me/submissions/7f6d5261-af75-4275-9d04-6a2b7f409f89

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_17.hex_5e.Thm_Formalism_FourierDecayAlt_P_MAx1_An_zLC_dir
import Theorems.hex_8a.hex_36.Thm_Formalism_FourierDecayAlt_P_MAx1_An_conj_dl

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
namespace Formalism.FourierDecayAlt.P.MAx1.An
theorem _root_.solution (v w : M.Var r) :
    cL w (Complex.I • dirE v) = (if (ofLex w).2 = 0 then Complex.I else -Complex.I) * dl v w := by
  have hs : zLC w (Complex.I • dirE v) = Complex.I * zLC w (dirE v) := by rw [map_smul, smul_eq_mul]
  unfold cL
  split_ifs
  · rw [ContinuousLinearMap.coe_restrictScalars', hs, zLC_dir]
  · simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, hs, zLC_dir, map_mul, conj_dl, Complex.conj_I]
end Formalism.FourierDecayAlt.P.MAx1.An
