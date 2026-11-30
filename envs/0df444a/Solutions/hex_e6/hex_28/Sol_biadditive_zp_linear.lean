-- Prove2me | solution 1 for biadditive_zp_linear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:25:51.5184+00:00
-- url     : https://prove2.me/submissions/dc768692-d84d-48af-8451-190e2a925e01

import Definitions.hex_ae.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BiadditivePadicLinear_BiaddZpLinOf
import Definitions.hex_ab.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BiadditivePadicLinear_BiadditiveContinuousPadic
import Definitions.hex_8b.hex_5f.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_BiaddZpLin
import Theorems.hex_8f.hex_e4.Thm_PI_BiaddZpLinW_biaddZpLin_of
import Theorems.hex_b8.hex_bc.Thm_PI_BiaddZpLinW_biadditive_continuous_padic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.BiaddZpLin.Target :=
  PI.BiaddZpLinW.biaddZpLin_of PI.BiaddZpLinW.biadditive_continuous_padic
