-- Prove2me | Theorems.hex_02.hex_2a.Thm_Formalism_MainNotions_S_Pv_Mom_twD_eI_succ
-- name    : Formalism.MainNotions.S.Pv.Mom.twD_eI_succ
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:40:14.154596+00:00
-- url     : https://prove2.me/theorems/022ad443-bd48-5fe9-a02d-1965b39e382d
-- title:
--   Mom: tw D e I succ
-- statement:
--   The Mom construction uses the tw D e I succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/MomTw.lean#L144-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/MomTw.lean#L144-L149

import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_95.hex_d7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_MomTw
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
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.Mom
open Formalism.QuantumDeterminants
variable {k r : ℕ}

theorem Formalism.MainNotions.S.Pv.Mom.twD_eI_succ (a : ℕ) (ha : a + 1 < r) (hi : a < 2 * r + k + 1) (hi' : a + 1 < 2 * r + k + 1) :
    twD k r ⟨a, hi⟩ * star (twD k r ⟨a + 1, hi'⟩) = -Complex.I := by sorry
