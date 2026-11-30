-- Prove2me | Theorems.hex_3e.hex_78.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_LT_trR_eq
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT.trR_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:50:25.856691+00:00
-- url     : https://prove2.me/theorems/3e781d0a-7931-5658-8807-38365f529aba
-- title:
--   LT: tr R eq
-- statement:
--   The LT construction uses the tr R eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PLemTEmb.lean#L17-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PLemTEmb.lean#L17-L23

import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
import Definitions.hex_9b.hex_74.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLemTAmgm
import Definitions.hex_7f.hex_63.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLemTEmb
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

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT.trR_eq (a : E) : trR a = ((Algebra.trace ℚ E a : ℚ) : ℝ) := by sorry
