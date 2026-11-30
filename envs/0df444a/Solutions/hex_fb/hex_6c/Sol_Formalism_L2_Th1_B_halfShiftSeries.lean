-- Prove2me | solution 1 for Formalism.L2.Th1.B.halfShiftSeries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:38:19.763799+00:00
-- url     : https://prove2.me/submissions/17e43922-5e0c-43d0-ba40-47c4fcec35c7

import Definitions.hex_b7.hex_4c.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalI
import Definitions.hex_9a.hex_49.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_FibreIntegerInstanceHolds
import Definitions.hex_01.hex_87.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_NormXLeOneOfNotInKernel
import Definitions.hex_1a.hex_ac.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_Th0TwoAnalyticOf
import Definitions.hex_56.hex_6d.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalJ
import Theorems.hex_15.hex_a3.Thm_Formalism_L2_Th1_B_Fib_half_shift_series_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.B
namespace Formalism.L2.Th1.B
theorem _root_.solution : HalfShiftSeries := Fib.half_shift_series_holds
end Formalism.L2.Th1.B
