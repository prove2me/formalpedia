-- Prove2me | Theorems.hex_02.hex_51.Thm_GlobalTheory_LvT_TwSharp_tupleChainSharpColumnValuation_of_twisted
-- name    : GlobalTheory.LvT.TwSharp.tupleChainSharpColumnValuation_of_twisted
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:44:23.491211+00:00
-- url     : https://prove2.me/theorems/0251a394-2b07-55f7-9623-dd7632f1fee0
-- title:
--   Tw Sharp: tuple Chain Sharp Column Valuation of twisted
-- statement:
--   The Tw Sharp construction uses the tuple Chain Sharp Column Valuation of twisted property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TupleChainSharpColumnValuationOfTwisted.lean#L25-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TupleChainSharpColumnValuationOfTwisted.lean#L25-L38

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_60.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TupleChainSharpColumnValuationOfTwisted
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Classical NumberField GlobalTheory.LvT
open Formalism.MainNotions.product_first_zeroth_parts (Ow tops wsum ten blk nfAll CSpan IntSpan Nm_succ wSh cTw)
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.TwSharp
variable {D : D7} {u : D.what₂.Word}

theorem GlobalTheory.LvT.TwSharp.tupleChainSharpColumnValuation_of_twisted : ∀ (D : D7) (u : D.what₂.Word) (Tw : TwForms D) (μ : D.what₂.Tup),
    Step0Tie Tw u μ → Conclusion5Sharp (tw Tw u μ) → TupleChainSharpColumnValuation Tw u μ := by sorry
