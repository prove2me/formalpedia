-- Prove2me | Theorems.hex_26.hex_c5.Thm_Formalism_MainNotions_AuxBlock8_Pf_hP_ne_zero_of_cand
-- name    : Formalism.MainNotions.AuxBlock8.Pf.hP_ne_zero_of_cand
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T18:54:24.977896+00:00
-- url     : https://prove2.me/theorems/26c5fd58-af97-5483-8306-0206a6b06b29
-- title:
--   Pf: h P ne zero of cand
-- statement:
--   The Pf construction uses the h P ne zero of cand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/NotSingularOfCentral.lean#L610-L617
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/NotSingularOfCentral.lean#L610-L617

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

theorem Formalism.MainNotions.AuxBlock8.Pf.hP_ne_zero_of_cand (K : Consts) (p : ℕ) (hc : Cand D L K p) : hP D p ≠ 0 := by sorry
