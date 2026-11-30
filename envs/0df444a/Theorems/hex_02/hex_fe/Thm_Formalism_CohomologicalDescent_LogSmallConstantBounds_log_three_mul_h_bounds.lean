-- Prove2me | Theorems.hex_02.hex_fe.Thm_Formalism_CohomologicalDescent_LogSmallConstantBounds_log_three_mul_h_bounds
-- name    : Formalism.CohomologicalDescent.LogSmallConstantBounds.log_three_mul_h_bounds
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-24T22:44:22.692054+00:00
-- url     : https://prove2.me/theorems/02fe8091-8e34-43cb-a2a0-6103d8639caa
-- title:
--   Log Small Constant Bounds: log three mul h bounds
-- statement:
--   The Log Small Constant Bounds construction uses the log three mul h bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/ParameterBounds.lean#L151-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/ParameterBounds.lean#L151-L161

import Definitions.hex_97.hex_1c.Def_Formalism_PieriBlockIdeals_MertensReciprocalElementary
import Definitions.hex_d4.hex_49.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_SharperSizeNeedsMleKFalse
import Definitions.hex_69.hex_7a.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LocalComponentGL
import Definitions.hex_e6.hex_5d.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LogarithmEquivalence
import Definitions.hex_23.hex_36.Def_Formalism_RankGapBounds_RankGapProofs_CardLargePrimeFactorsLeOneHolds
import Definitions.hex_c7.hex_c2.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_ParameterBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LogSmallConstantBounds
open Classical

theorem Formalism.CohomologicalDescent.LogSmallConstantBounds.log_three_mul_h_bounds {P : Par} (H : P.Hyp) (G : P.Large) :
    P.L ≤ Real.log (3 * P.h) ∧ Real.log (3 * P.h) ≤ P.L + Real.log 6 := by sorry
