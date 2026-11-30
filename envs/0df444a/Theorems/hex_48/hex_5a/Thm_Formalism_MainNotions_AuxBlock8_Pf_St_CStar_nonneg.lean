-- Prove2me | Theorems.hex_48.hex_5a.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_CStar_nonneg
-- name    : Formalism.MainNotions.AuxBlock8.Pf.St.CStar_nonneg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:46:11.103117+00:00
-- url     : https://prove2.me/theorems/485a615a-2c4c-56a8-8597-69cc9f0c3441
-- title:
--   St: CStar nonneg
-- statement:
--   The St construction uses the CStar nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/StarNum.lean#L204-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/StarNum.lean#L204-L210

import Definitions.hex_00.hex_c7.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PartnerCountOfCentral
import Definitions.hex_12.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_StarNum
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
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.St

theorem Formalism.MainNotions.AuxBlock8.Pf.St.CStar_nonneg (eps : ℝ) (K : Consts) (hK : K.Nonneg) (C31 : ℝ) (hC31 : 0 < C31) : 0 ≤ CStar eps K C31 := by sorry
