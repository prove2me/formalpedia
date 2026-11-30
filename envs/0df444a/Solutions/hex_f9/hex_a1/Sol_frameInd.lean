-- Prove2me | solution 1 for frameInd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:23:00.556033+00:00
-- url     : https://prove2.me/submissions/4c595b4f-5db9-419c-ae1a-5df7f44471ca

import Definitions.hex_53.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FrameInduction_FrameInductionOf
import Definitions.hex_5f.hex_b5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FrameInduction_QBuild
import Definitions.hex_37.hex_9c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FrameInduction_ColsConjTranspose
import Definitions.hex_6a.hex_7b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_FrameInd
import Theorems.hex_df.hex_6e.Thm_PI_FrameInd_UPosW_uPos_of
import Theorems.hex_1a.hex_d7.Thm_PI_FrameInd_frame_induction_of
import Theorems.hex_4d.hex_f5.Thm_PI_FrameInd_negative_bound
import Theorems.hex_d2.hex_13.Thm_PI_FrameInd_signStep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : Formalism.FourierDecayAlt.C2.GramIndependentSignature :=
  PI.FrameInd.frame_induction_of PI.FrameInd.signStep (PI.FrameInd.UPosW.uPos_of PI.FrameInd.negative_bound)
