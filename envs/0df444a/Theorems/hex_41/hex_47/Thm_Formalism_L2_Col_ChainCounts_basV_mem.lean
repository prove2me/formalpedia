-- Prove2me | Theorems.hex_41.hex_47.Thm_Formalism_L2_Col_ChainCounts_basV_mem
-- name    : Formalism.L2.Col.ChainCounts.basV_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T16:17:52.945232+00:00
-- url     : https://prove2.me/theorems/41478d24-9eca-56c6-b8fe-185b1adf21eb
-- title:
--   Chain Counts: bas V mem
-- statement:
--   The Chain Counts construction uses the bas V mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/ChainCounts.lean#L163-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/ChainCounts.lean#L163-L175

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

theorem Formalism.L2.Col.ChainCounts.basV_mem (P : HeightOneSpectrum (𝓞 E)) (N : ℕ) (e : ℕ → ℤ) (l : Fin N) :
    basV (E := E) (qOf P) N e l ∈ LocE.sclLat P (qOf P) N e := by sorry
