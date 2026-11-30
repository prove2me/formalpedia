-- Prove2me | Theorems.hex_39.hex_a2.Thm_PositivityTheory_HtPt_Famproj_exists_den
-- name    : PositivityTheory.HtPt.Famproj.exists_den
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:43:52.066524+00:00
-- url     : https://prove2.me/theorems/39a28c6e-91bb-5d94-a424-745e7f0d93fd
-- title:
--   Famproj: exists den
-- statement:
--   The Famproj construction uses the exists den property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/FamprojAlg.lean#L196-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/FamprojAlg.lean#L196-L204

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

theorem PositivityTheory.HtPt.Famproj.exists_den (E : Type) [Field E] [NumberField E] :
    ∃ n : ℤ, n ≠ 0 ∧ ∀ k, ∃ z : 𝓞 E, (n : E) * dualInt E k = z := by sorry
