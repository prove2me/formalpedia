-- Prove2me | Theorems.hex_41.hex_d0.Thm_PositivityTheory_HtPt_Famproj_exists_emb
-- name    : PositivityTheory.HtPt.Famproj.exists_emb
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:44:24.232716+00:00
-- url     : https://prove2.me/theorems/41d0730c-1ed6-554d-a30a-a50f3ed1c5c3
-- title:
--   Famproj: exists emb
-- statement:
--   The Famproj construction uses the exists emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/FamprojAlg.lean#L206-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/FamprojAlg.lean#L206-L226

import Mathlib
import Definitions.hex_09.hex_d5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LeadMinor
import Definitions.hex_ba.hex_e4.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FamprojAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Famproj
open NumberField GlobalTheory.CompanionTheory.Ar.HT

theorem PositivityTheory.HtPt.Famproj.exists_emb (E : Type) [Field E] [NumberField E] (F : IntermediateField ℚ ℂ)
    (hF : ∀ (τ : E →+* ℂ) (a : E), τ a ∈ F) {Ω : Type} [Field Ω] (j : F →+* Ω) (σ : E →+* Ω) :
    ∃ τ : E →+* ℂ, σ = j.comp (τ.codRestrict F (hF τ)) := by sorry
