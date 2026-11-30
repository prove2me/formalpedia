-- Prove2me | Theorems.hex_16.hex_18.Thm_Formalism_MainNotions_AuxBlock8_Pf_logb_facts
-- name    : Formalism.MainNotions.AuxBlock8.Pf.logb_facts
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T07:51:21.672324+00:00
-- url     : https://prove2.me/theorems/16185888-52b5-445f-9ec2-32bbda8a985f
-- title:
--   Pf: logb facts
-- statement:
--   The Pf construction uses the logb facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/NotSingularOfCentral.lean#L119-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/NotSingularOfCentral.lean#L119-L126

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

theorem Formalism.MainNotions.AuxBlock8.Pf.logb_facts (s : Scale) (p : ℕ) (hp : p.Prime) :
    0 ≤ Real.logb p s.a ∧ 0 ≤ Real.logb p (2 * s.a) ∧ Real.logb p (2 * s.a) ≤ 2 * Real.logb p s.a := by sorry
