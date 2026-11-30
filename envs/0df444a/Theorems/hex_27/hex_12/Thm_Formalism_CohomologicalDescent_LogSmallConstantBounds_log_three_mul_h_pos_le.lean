-- Prove2me | Theorems.hex_27.hex_12.Thm_Formalism_CohomologicalDescent_LogSmallConstantBounds_log_three_mul_h_pos_le
-- name    : Formalism.CohomologicalDescent.LogSmallConstantBounds.log_three_mul_h_pos_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-24T22:44:17.150797+00:00
-- url     : https://prove2.me/theorems/2712ffe9-4562-4801-9fea-606a2a08774e
-- title:
--   Log Small Constant Bounds: log three mul h pos le
-- statement:
--   The Log Small Constant Bounds construction uses the log three mul h pos le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/ParameterBounds.lean#L163-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/ParameterBounds.lean#L163-L168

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

theorem Formalism.CohomologicalDescent.LogSmallConstantBounds.log_three_mul_h_pos_le {P : Par} (H : P.Hyp) (G : P.Large) :
    0 < Real.log (3 * P.h) ∧ Real.log (3 * P.h) ≤ 2 * P.L := by sorry
