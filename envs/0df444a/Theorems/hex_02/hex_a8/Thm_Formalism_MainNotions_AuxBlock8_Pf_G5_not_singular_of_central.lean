-- Prove2me | Theorems.hex_02.hex_a8.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_not_singular_of_central
-- name    : Formalism.MainNotions.AuxBlock8.Pf.G5.not_singular_of_central
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T18:45:40.510894+00:00
-- url     : https://prove2.me/theorems/02a8cc54-3e32-5943-b559-38bea8b1097e
-- title:
--   G5: not singular of central
-- statement:
--   The G5 construction uses the not singular of central property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/DfcHigh.lean#L92-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/DfcHigh.lean#L92-L97

import Definitions.hex_59.hex_77.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PrimeRpowNegLevelLe
import Definitions.hex_2f.hex_30.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_DfcHigh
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
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.G5
variable {D : D7} {L : SizeData₂ D}

theorem Formalism.MainNotions.AuxBlock8.Pf.G5.not_singular_of_central {p : ℕ} (h : IsResidueClassZero D p) : ¬ IsSg D p := by sorry
