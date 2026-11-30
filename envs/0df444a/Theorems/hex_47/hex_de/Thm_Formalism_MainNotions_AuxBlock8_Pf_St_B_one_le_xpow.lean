-- Prove2me | Theorems.hex_47.hex_de.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_B_one_le_xpow
-- name    : Formalism.MainNotions.AuxBlock8.Pf.St.B.one_le_xpow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:46:08.020632+00:00
-- url     : https://prove2.me/theorems/47de6622-e77d-5a31-9937-f33385ff1fbb
-- title:
--   B: one le xpow
-- statement:
--   The B construction uses the one le xpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/StarNumB.lean#L21-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/StarNumB.lean#L21-L21

import Definitions.hex_47.hex_df.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NumData
import Definitions.hex_31.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_StarNumB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G Filter
open Formalism.MainNotions.AuxBlock8.Pf.G5.Nu
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.St Formalism.MainNotions.AuxBlock8.Pf.St.B

theorem Formalism.MainNotions.AuxBlock8.Pf.St.B.one_le_xpow (s : Scale) (y : ℝ) (hy : 0 ≤ y) : 1 ≤ s.x ^ y := by sorry
