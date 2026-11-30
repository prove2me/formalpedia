-- Prove2me | Theorems.hex_1c.hex_26.Thm_Formalism_MainNotions_AuxBlock8_Pf_bs_nsmul
-- name    : Formalism.MainNotions.AuxBlock8.Pf.bs_nsmul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:59:59.183466+00:00
-- url     : https://prove2.me/theorems/1c262d24-93dd-50b5-a345-d60a09332e72
-- title:
--   Pf: bs nsmul
-- statement:
--   The Pf construction uses the bs nsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/NotSingularOfCentral.lean#L223-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/NotSingularOfCentral.lean#L223-L226

import Definitions.hex_1d.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_TsumTruncatedShiftLe
import Definitions.hex_65.hex_5a.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NotSingularOfCentral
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
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf
variable {D : D7} {L : SizeData₂ D}

theorem Formalism.MainNotions.AuxBlock8.Pf.bs_nsmul (X : Inst D L) (h t : HH D) (i : ℕ) : X.bs h (t + i • h) = X.bs h t := by sorry
