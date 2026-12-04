-- Prove2me | Theorems.hex_1c.hex_c6.Thm_GlobalTheory_Diag_PG_Wit_rcd_datum
-- name    : GlobalTheory.Diag.PG.Wit.rcd_datum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T18:43:50.273601+00:00
-- url     : https://prove2.me/theorems/1cc60b27-dd53-51af-bf75-fb95b0713918
-- title:
--   Wit: rcd datum
-- statement:
--   The Wit construction uses the rcd datum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/SmallHostRootDiscriminantLe.lean#L300-L306
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/SmallHostRootDiscriminantLe.lean#L300-L306

import Mathlib
import Definitions.hex_1b.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e0.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SecondLabelsNonempty
import Definitions.hex_23.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SmallHostRootDiscriminantLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Diag GlobalTheory.Diag.PG GlobalTheory.Diag.PG.Wit
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ NumberField
variable {R : Ranks} {x eps : ℝ} {Del h : ℕ}

theorem GlobalTheory.Diag.PG.Wit.rcd_datum (H : Host R) (A : Arith H) (G : LocalGap H) (N : Num R x eps Del h) (Gam : ℝ) (hG : 1 < Gam) {J : ℕ}
    (hJ : TopsCoset H J) (hm : 2 * R.m ≤ 2 ^ R.e) :
    OneScale (rcd H A G N Gam hG) x eps (2 * (R.m : ℝ) * h) ∧ Nodes (rcd H A G N Gam hG) x eps ∧
      EvenCentres (rcd H A G N Gam hG) ∧ DelInt (rcd H A G N Gam hG) := by sorry
