-- Prove2me | Theorems.hex_2d.hex_53.Thm_PositivityTheory_Xgn_MonogenicSeparating_sep_poly
-- name    : PositivityTheory.Xgn.MonogenicSeparating.sep_poly
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T04:31:41.738697+00:00
-- url     : https://prove2.me/theorems/2d5393c0-a07e-4a23-b2cc-72a7067bc4c3
-- title:
--   Monogenic Separating: sep poly
-- statement:
--   The Monogenic Separating construction uses the sep poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ExistsMonogenicSeparating.lean#L42-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ExistsMonogenicSeparating.lean#L42-L71

import Mathlib
import Definitions.hex_29.hex_9b.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ExistsMonogenicSeparating
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.MonogenicSeparating
open Polynomial TensorProduct

theorem PositivityTheory.Xgn.MonogenicSeparating.sep_poly (E : Type) [Field E] [NumberField E] (P : Ideal (𝓞 E)) (hP : P.IsPrime)
    (a : 𝓞 E) : ∃ h : ℤ[X], aeval a h ∈ P ∧ aeval a (derivative h) ∉ P := by sorry
