-- Prove2me | Theorems.hex_2c.hex_4d.Thm_GlobalTheory_HCEntries_bT_le
-- name    : GlobalTheory.HCEntries.bT_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:42:29.410836+00:00
-- url     : https://prove2.me/theorems/2c4d61e7-dcab-5a35-af4b-82e1f4f18e2b
-- title:
--   HCEntries: b T le
-- statement:
--   The HCEntries construction uses the b T le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/OneLeLetterBlockLength.lean#L76-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/OneLeLetterBlockLength.lean#L76-L94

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

theorem GlobalTheory.HCEntries.bT_le (hLa : SizeLa L) (hR : SizeRho L) (hB : SizeBot L) (t : D.host.TT) :
    (L.bT t : ℝ) ≤ 5 / 4 * L.sc.b' := by sorry
