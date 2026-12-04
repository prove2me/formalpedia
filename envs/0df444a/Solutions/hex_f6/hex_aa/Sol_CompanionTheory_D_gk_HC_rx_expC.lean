-- Prove2me | solution 1 for CompanionTheory.D.gk.HC.rx_expC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:48:50.966247+00:00
-- url     : https://prove2.me/submissions/699f9905-2802-4854-abdc-044447620008

import Definitions.hex_4b.hex_ce.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_Clause1
import Definitions.hex_8c.hex_23.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnipotentCorrectionU1_DjCurveA
import Definitions.hex_77.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExpFromBlocks
import Definitions.hex_1e.hex_7a.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_PCDesc
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_e2.hex_0f.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_LeviExponential_exp_reindex


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.HC
open Formalism.BasicNotions.TH (GrpData URep GKMod)
variable {p q : ℕ}
namespace CompanionTheory.D.gk.HC
theorem _root_.solution (X : Formalism.BasicNotions.TH.Mat p q) : rx (NormedSpace.exp X) = NormedSpace.exp (rx X) :=
  (Formalism.FourierDecayAlt.P.WirtingerOperators.LeviExponential.exp_reindex finSumFinEquiv X).symm
end CompanionTheory.D.gk.HC
