-- Prove2me | solution 3 for Formalism.L2.FormalSeriesBounds.LogEx.logSt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:36:29.003553+00:00
-- url     : https://prove2.me/submissions/a60a04ea-a740-4750-a812-9e358830e9e5

import Definitions.hex_6a.hex_0a.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLogExSt
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_cf.hex_81.Def_Formalism_LocalToGlobal_CharacterGerms_PoincEx
import Definitions.hex_54.hex_15.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLogSt
import Theorems.hex_e5.hex_14.Thm_Formalism_L2_FormalSeriesBounds_LogEx_logSt_of
import Theorems.hex_3b.hex_ac.Thm_Formalism_L2_FormalSeriesBounds_LogEx_poincSt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.LogEx
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries PartialDerivEval
namespace Formalism.L2.FormalSeriesBounds.LogEx
theorem _root_.solution : LogSt := logSt_of poincSt
end Formalism.L2.FormalSeriesBounds.LogEx
