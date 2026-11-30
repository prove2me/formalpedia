-- Prove2me | Theorems.hex_48.hex_87.Thm_Formalism_MainNotions_AuxBlock8_Pf_a_bounds
-- name    : Formalism.MainNotions.AuxBlock8.Pf.a_bounds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T07:37:44.635075+00:00
-- url     : https://prove2.me/theorems/48872a5c-b049-40f5-bb4c-e233a18b7275
-- title:
--   Pf: a bounds
-- statement:
--   The Pf construction uses the a bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/NotSingularOfCentral.lean#L91-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/NotSingularOfCentral.lean#L91-L105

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

theorem Formalism.MainNotions.AuxBlock8.Pf.a_bounds (P : ParameterChoice' D L) (a b : HH D → ℤ) (hW : InWin L a b) (s : HH D) (hs : s ∈ D.host.TT) :
    L.sc.a ≤ (a s : ℝ) ∧ (a s : ℝ) ≤ 6 / 5 * L.sc.a ∧ 2 * cG L ≤ (a s : ℝ) ∧ 0 ≤ al L a s ∧
      al L a s ≤ 6 / 5 * L.sc.a := by sorry
