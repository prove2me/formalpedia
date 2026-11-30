-- Prove2me | Theorems.hex_02.hex_e7.Thm_Formalism_MainNotions_ColumnSystems_Pf_tieSum
-- name    : Formalism.MainNotions.ColumnSystems.Pf.tieSum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:23:48.318127+00:00
-- url     : https://prove2.me/theorems/02e7b243-edc3-51f0-8d0f-5c1a26d3a640
-- title:
--   Pf: tie Sum
-- statement:
--   The Pf construction uses the tie Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/SegmentChainDegreeEven.lean#L14-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/SegmentChainDegreeEven.lean#L14-L46

import Definitions.hex_4f.hex_9c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KLettersDegEven
import Definitions.hex_83.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentChainDegreeEven
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Function
variable {s r : ℕ}

theorem Formalism.MainNotions.ColumnSystems.Pf.tieSum (S : SegData s) (jl : Fin S.t → ℕ) (a : ℕ) :
    (∑ l : Fin S.t, if a = 2 * (S.sigma + l.val) ∨ a = 2 * (S.sigma + l.val) + 1 then jl l else 0) =
      jE S jl (a / 2) := by sorry
