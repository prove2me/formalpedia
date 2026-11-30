-- Prove2me | Theorems.hex_18.hex_60.Thm_SheetDecomposition_val_eq_of_span_eq
-- name    : SheetDecomposition.val_eq_of_span_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:18:15.060966+00:00
-- url     : https://prove2.me/theorems/186055ec-525b-5400-8a7f-3df24c1fe998
-- title:
--   Sheet Decomposition: val eq of span eq
-- statement:
--   The Sheet Decomposition construction uses the val eq of span eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/DegPushFibLinkA.lean#L154-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/DegPushFibLinkA.lean#L154-L157

import Definitions.hex_d3.hex_02.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushDefs
import Definitions.hex_e4.hex_8c.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushFibLinkA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open GlobalTheory.CompanionTheory.Ar
variable {Ω₃ : Type} [Field Ω₃] (O : ValuationSubring Ω₃)

theorem SheetDecomposition.val_eq_of_span_eq {Ω : Type} [Field Ω] (i : Ω →+* Ω₃) (R : Subring Ω) (hR : ∀ a ∈ R, i a ∈ O) {x y : Ω}
    (h : Submodule.span R {x} = Submodule.span R {y}) : O.valuation (i x) = O.valuation (i y) := by sorry
