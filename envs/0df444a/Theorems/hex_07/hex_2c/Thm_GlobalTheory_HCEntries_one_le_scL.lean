-- Prove2me | Theorems.hex_07.hex_2c.Thm_GlobalTheory_HCEntries_one_le_scL
-- name    : GlobalTheory.HCEntries.one_le_scL
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T08:13:27.006488+00:00
-- url     : https://prove2.me/theorems/072cd89b-faf3-4e8b-a20e-ad82f8e0b620
-- title:
--   HCEntries: one le sc L
-- statement:
--   The HCEntries construction uses the one le sc L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/OneLeLetterBlockLength.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/OneLeLetterBlockLength.lean#L10-L11

import Mathlib
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_e0.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_OneLeLetterBlockLength
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.HCEntries
variable {D : D7} {L : SizeData₂ D}

theorem GlobalTheory.HCEntries.one_le_scL (L : SizeData₂ D) : 1 ≤ L.sc.L := by sorry
