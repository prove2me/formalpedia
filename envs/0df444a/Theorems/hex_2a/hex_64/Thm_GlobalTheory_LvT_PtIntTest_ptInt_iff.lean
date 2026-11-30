-- Prove2me | Theorems.hex_2a.hex_64.Thm_GlobalTheory_LvT_PtIntTest_ptInt_iff
-- name    : GlobalTheory.LvT.PtIntTest.ptInt_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:42:41.846782+00:00
-- url     : https://prove2.me/theorems/2a644a45-4f4d-5c08-8502-4ac07bd34bf2
-- title:
--   Pt Int Test: pt Int iff
-- statement:
--   The Pt Int Test construction uses the pt Int iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/PlaceInjectivity/NotPtIntZeroTarget.lean#L13-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/PlaceInjectivity/NotPtIntZeroTarget.lean#L13-L46

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_96.hex_4b.Def_Formalism_LocalRingCardinality_SpanPowerMembership_FmZeroHLatEmpty
import Definitions.hex_9c.hex_d0.Def_Development_AbelianVarietyTheory_Counterexamples_PlaceInjectivity_NotPtIntZeroTarget
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.PtIntTest
open Formalism.BasicNotions Classical NumberField
variable {D : D7} {u : D.what₂.Word}

theorem GlobalTheory.LvT.PtIntTest.ptInt_iff (X : Ch D u) : PtInt X ↔
    ∀ x ∈ (X.fm.lat D.R.m).L, ∃ y ∈ X.fm.ptLat.L, X.fm.ptEmb y = Pt X (X.fm.emb D.R.m x) := by sorry
