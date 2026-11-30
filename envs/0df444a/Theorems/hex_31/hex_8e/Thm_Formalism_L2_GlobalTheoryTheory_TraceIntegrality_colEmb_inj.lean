-- Prove2me | Theorems.hex_31.hex_8e.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_colEmb_inj
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.colEmb_inj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T17:05:06.994055+00:00
-- url     : https://prove2.me/theorems/318e4f71-b359-57a0-a0b6-656952798776
-- title:
--   Trace Integrality: col Emb inj
-- statement:
--   The Trace Integrality construction uses the col Emb inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/ColAddGenCastSuccRename.lean#L146-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/ColAddGenCastSuccRename.lean#L146-L149

import Definitions.hex_60.hex_6a.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingLinkFamilyNormalised
import Definitions.hex_fc.hex_64.Def_Formalism_BranchSandwichDivisors_StatementW
import Definitions.hex_83.hex_b8.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ColAddGenCastSuccRename
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open MvPolynomial Formalism.BasicNotions Formalism.GradedWeylDivisibility Formalism.MainNotions.flipTwoThree

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.colEmb_inj (r n : ℕ) : Function.Injective (colEmb r n) := by sorry
