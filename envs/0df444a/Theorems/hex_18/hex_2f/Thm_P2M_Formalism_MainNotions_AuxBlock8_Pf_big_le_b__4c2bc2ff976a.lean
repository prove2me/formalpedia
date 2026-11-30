-- Prove2me | Theorems.hex_18.hex_2f.Thm_P2M_Formalism_MainNotions_AuxBlock8_Pf_big_le_b__4c2bc2ff976a
-- name    : P2M_Formalism_MainNotions_AuxBlock8_Pf_big_le_b__4c2bc2ff976a
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:59:20.546755+00:00
-- url     : https://prove2.me/theorems/182f81d4-8ede-5c3d-bbab-d18f8455d367
-- title:
--   P2 M Formalism Main Notions Aux Block8 Pf big le b  4c2bc2ff976a: P2 M Formalism Main Notions Aux Block8 Pf big le b  4c2bc2ff976a
-- statement:
--   The P2 M Formalism Main Notions Aux Block8 Pf big le b  4c2bc2ff976a construction uses the P2 M Formalism Main Notions Aux Block8 Pf big le b  4c2bc2ff976a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/MeanNum.lean#L337-L345
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/MeanNum.lean#L337-L345

import Definitions.hex_65.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SlopeEstimateOfLemmaBSlopeLine
import Definitions.hex_fe.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_MeanNum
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
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf

theorem P2M_Formalism_MainNotions_AuxBlock8_Pf_big_le_b__4c2bc2ff976a (s : Scale) (n : ℕ) (u : ℝ) (h : n * Real.log s.x + u + s.x ^ (s.eps / 3) ≤ s.x ^ s.eps) :
    s.x ^ (n + 1) * Real.exp u ≤ s.b' := by sorry

alias «Formalism».«MainNotions».«AuxBlock8».«Pf».«big_le_b'» := P2M_Formalism_MainNotions_AuxBlock8_Pf_big_le_b__4c2bc2ff976a
