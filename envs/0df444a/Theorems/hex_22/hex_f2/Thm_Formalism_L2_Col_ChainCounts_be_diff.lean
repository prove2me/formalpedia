-- Prove2me | Theorems.hex_22.hex_f2.Thm_Formalism_L2_Col_ChainCounts_be_diff
-- name    : Formalism.L2.Col.ChainCounts.be_diff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T16:17:49.585247+00:00
-- url     : https://prove2.me/theorems/22f2b647-9a63-56b5-8699-23d38f2948e1
-- title:
--   Chain Counts: be diff
-- statement:
--   The Chain Counts construction uses the be diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/ChainCounts.lean#L352-L384
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/ChainCounts.lean#L352-L384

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

theorem Formalism.L2.Col.ChainCounts.be_diff {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))} {d : Deco E n ST SG} (hd : d.Ok) (w : SG) (hU : UnifAt w.1)
    {y y' : Sp E n} (hy : ((qOf w.1 : ℕ) : E) • y ∈ d.at w.1) (hy' : ((qOf w.1 : ℕ) : E) • y' ∈ d.at w.1)
    (h : d.be w (((qOf w.1 : ℕ) : E) • y) = d.be w (((qOf w.1 : ℕ) : E) • y')) : y - y' ∈ d.at w.1 := by sorry
