-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.BetaCut.betaInfCoef_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:21:09.601155+00:00
-- url     : https://prove2.me/submissions/897b9bb1-6418-4bee-9504-bd0c07eb141a

import Definitions.hex_bd.hex_a7.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_BetaInfCoefNZ
import Definitions.hex_26.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_SchurDecayBounds_SchurH
import Definitions.hex_0b.hex_25.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_RowsFinalBetaInf
import Theorems.hex_47.hex_78.Thm_PI_BICNZ_betaInfCoefNZ_proof_of
import Theorems.hex_70.hex_3c.Thm_PI_WBL_NIS_schurH


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.BetaCut
namespace Formalism.MainNotions.S.Pv.BetaCut
theorem _root_.solution : BetaInfCoefNZ := PI.BICNZ.betaInfCoefNZ_proof_of PI.WBL.NIS.schurH
end Formalism.MainNotions.S.Pv.BetaCut
