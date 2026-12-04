-- Prove2me | Theorems.hex_46.hex_ac.Thm_Formalism_L2_Col_ChainCounts_mem_flagG_of_qinv
-- name    : Formalism.L2.Col.ChainCounts.mem_flagG_of_qinv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T16:18:32.590028+00:00
-- url     : https://prove2.me/theorems/46ac4e0f-a218-59db-b4e7-54afe58a7373
-- title:
--   Chain Counts: mem flag G of qinv
-- statement:
--   The Chain Counts construction uses the mem flag G of qinv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/ChainCounts.lean#L254-L259
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/ChainCounts.lean#L254-L259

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
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem Formalism.L2.Col.ChainCounts.mem_flagG_of_qinv (P : HeightOneSpectrum (𝓞 E)) (k₀ n c s : ℕ) {w : Sp E (n + c)}
    (hw : ((qOf P : E))⁻¹ • w ∈ LocE.lamY P (qOf P) n c fun i => i + 1) : w ∈ LocE.flagG P (qOf P) k₀ n c s := by sorry
