-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.dual_minor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:06:22.166675+00:00
-- url     : https://prove2.me/submissions/e74c06e4-7247-47f6-9900-8ecf7c19901f

import Definitions.hex_b8.hex_6f.Def_Formalism_HermitianCurvature_CapelliDeterminantAndBranching
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_f2.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegerProductCast_OfFnProdIntCast
import Definitions.hex_16.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeightMonotonicity
import Theorems.hex_53.hex_15.Thm_Formalism_FourierDecayAlt_P_DegreeMapArithmetic_glRel_dualE
import Theorems.hex_83.hex_95.Thm_Formalism_FourierDecayAlt_P_DegreeMapArithmetic_dm_qminorRow
import Theorems.hex_6a.hex_57.Thm_Formalism_FourierDecayAlt_P_line_form_of_minor
import Theorems.hex_4e.hex_09.Thm_PI_UnitaryGroupMassFormula_QmStar_qminor_rev_rev


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr DegreeMapArithmetic
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Qr.DualMinor := by
  intro V _ _ n E hE
  refine ⟨glRel_dualE E hE, fun t a b w => ?_⟩
  rw [← dm_qminorRow, ← line_form_of_minor _ n t E hE, PI.UnitaryGroupMassFormula.QmStar.qminor_rev_rev E hE]
end Formalism.FourierDecayAlt.P
