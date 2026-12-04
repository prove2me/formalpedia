-- Prove2me | Theorems.hex_44.hex_5f.Thm_Formalism_L2_Col_ChainCounts_unifAt_of_not_mem_sq
-- name    : Formalism.L2.Col.ChainCounts.unifAt_of_not_mem_sq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:19:14.530165+00:00
-- url     : https://prove2.me/theorems/445f817f-4306-5f6b-ad61-dc1b1841bc24
-- title:
--   Chain Counts: unif At of not mem sq
-- statement:
--   The Chain Counts construction uses the unif At of not mem sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/ChainCounts.lean#L77-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/ChainCounts.lean#L77-L105

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_af.hex_b8.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_ChainCounts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
open Formalism.L2.Col.ChainCounts
variable {E : Type} [Field E] [NumberField E]

theorem Formalism.L2.Col.ChainCounts.unifAt_of_not_mem_sq (P : HeightOneSpectrum (𝓞 E)) (h : ((qOf P : ℕ) : 𝓞 E) ∉ P.asIdeal ^ 2) : UnifAt P := by sorry
