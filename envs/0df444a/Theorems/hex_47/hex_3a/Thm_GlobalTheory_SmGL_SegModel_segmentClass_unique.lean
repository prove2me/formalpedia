-- Prove2me | Theorems.hex_47.hex_3a.Thm_GlobalTheory_SmGL_SegModel_segmentClass_unique
-- name    : GlobalTheory.SmGL.SegModel.segmentClass_unique
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:59:47.921536+00:00
-- url     : https://prove2.me/theorems/473a477b-28d4-53b5-be18-a3616ff7e82e
-- title:
--   Seg Model: segment Class unique
-- statement:
--   The Seg Model construction uses the segment Class unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/SubsingletonIrrClZero.lean#L32-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/SubsingletonIrrClZero.lean#L32-L37

import Mathlib
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_a6.hex_40.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SubsingletonIrrClZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.JHMult
open GlobalTheory GlobalTheory.SmGL GlobalTheory.SmGL.SegModel
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.SmGL.SegModel.segmentClass_unique {Z Z' : ∀ Δ : Segment k, IrrCl (GL (Fin (Δ.len * Δ.d)) k)}
    (h : IsSegmentClass k Z) (h' : IsSegmentClass k Z') : Z = Z' := by sorry
