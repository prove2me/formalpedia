-- Prove2me | Theorems.hex_15.hex_8f.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_LT_psi_apply
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT.psi_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:50:37.522283+00:00
-- url     : https://prove2.me/theorems/158fab9e-617a-54d6-9646-f853dc63ac5f
-- title:
--   LT: psi apply
-- statement:
--   The LT construction uses the psi apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PLemTEmb.lean#L83-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PLemTEmb.lean#L83-L84

import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
import Definitions.hex_9b.hex_74.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLemTAmgm
import Definitions.hex_7f.hex_63.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLemTEmb
import Theorems.hex_68.hex_0f.Thm_Formalism_HN_PlaceDecomposition_psi_apply
import Theorems.hex_63.hex_a2.Thm_Formalism_TwoAdicCyclotomicDecomposition_psi_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open scoped InnerProductSpace
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT
open Formalism.BasicNotions
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT.psi_apply {S : HSpace E} (M : Model S) (x : S.V) (p : Idx S) :
    psi M x p = if p.2.2 then (vec M p.1 x p.2.1).re else (vec M p.1 x p.2.1).im := by sorry
