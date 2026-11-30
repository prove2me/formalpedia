-- Prove2me | Theorems.hex_32.hex_62.Thm_P2M_Formalism_MainNotions_AuxBlock8_Pf_G5_X___eq_8473c541636f
-- name    : P2M_Formalism_MainNotions_AuxBlock8_Pf_G5_X___eq_8473c541636f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:59:18.978081+00:00
-- url     : https://prove2.me/theorems/326252f2-79c9-543d-9221-c5d160fff763
-- title:
--   P2 M Formalism Main Notions Aux Block8 Pf G5 X   eq 8473c541636f: P2 M Formalism Main Notions Aux Block8 Pf G5 X   eq 8473c541636f
-- statement:
--   The P2 M Formalism Main Notions Aux Block8 Pf G5 X   eq 8473c541636f construction uses the P2 M Formalism Main Notions Aux Block8 Pf G5 X   eq 8473c541636f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/SummableAndTsumLeTwoMulDivOfLeDivPow.lean#L240-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/SummableAndTsumLeTwoMulDivOfLeDivPow.lean#L240-L243

import Definitions.hex_85.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PrimeSums
import Definitions.hex_08.hex_1c.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SummableAndTsumLeTwoMulDivOfLeDivPow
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

theorem P2M_Formalism_MainNotions_AuxBlock8_Pf_G5_X___eq_8473c541636f (s : Scale) (n : ℕ) (hn : 1 ≤ n) : s.w'' n * s.X'' n = s.a := by sorry

alias «Formalism».«MainNotions».«AuxBlock8».«Pf».«G5».«X''_eq» := P2M_Formalism_MainNotions_AuxBlock8_Pf_G5_X___eq_8473c541636f
