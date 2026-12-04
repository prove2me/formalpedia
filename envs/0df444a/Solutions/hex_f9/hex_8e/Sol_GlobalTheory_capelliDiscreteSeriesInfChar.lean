-- Prove2me | solution 1 for GlobalTheory.capelliDiscreteSeriesInfChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T19:09:20.649959+00:00
-- url     : https://prove2.me/submissions/beba7f29-a6e6-4a7a-a140-95d0f579179c

import Mathlib
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_04.hex_af.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_DiscreteSeriesCharacters_DiscreteSeriesInfinitesimalCharacter
import Definitions.hex_3e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CapelliDiscreteSeriesInfChar
import Theorems.hex_3d.hex_5a.Thm_CompanionTheory_D_DSIC_discrete_series_infinitesimal_character


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : PI.DSInfCharCap.DSInfCharCap :=
  CompanionTheory.D.DSIC.discrete_series_infinitesimal_character
end GlobalTheory
