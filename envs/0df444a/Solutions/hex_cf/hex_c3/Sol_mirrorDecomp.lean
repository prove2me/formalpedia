-- Prove2me | solution 1 for mirrorDecomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:21:20.062688+00:00
-- url     : https://prove2.me/submissions/cce6be15-b73c-4b30-b057-7adcd56f001d

import Definitions.hex_6c.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MirrorDecomposition_MirrorDecompOf
import Definitions.hex_d6.hex_15.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_StabPairs
import Definitions.hex_c5.hex_09.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_EichlerTau
import Definitions.hex_c0.hex_3d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LowUniSplit
import Definitions.hex_90.hex_2c.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_MirrorDecomp
import Theorems.hex_39.hex_3e.Thm_P2M_PI_MirrorSection__mirrorDecomp_of_9f447199b0f9
import Theorems.hex_77.hex_fa.Thm_eichlerTau
import Theorems.hex_46.hex_12.Thm_lowUniSplit
import Theorems.hex_ed.hex_b8.Thm_stabPairs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : Formalism.FourierDecayAlt.C2.MirrorDecomp :=
  PI.MirrorSection₂.mirrorDecomp_of stabPairs eichlerTau lowUniSplit
