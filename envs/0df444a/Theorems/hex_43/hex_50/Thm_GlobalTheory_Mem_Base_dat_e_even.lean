-- Prove2me | Theorems.hex_43.hex_50.Thm_GlobalTheory_Mem_Base_dat_e_even
-- name    : GlobalTheory.Mem.Base.dat_e_even
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:07:43.24624+00:00
-- url     : https://prove2.me/theorems/435041dc-61dd-5d2a-9b41-230fdf751adf
-- title:
--   Base: dat e even
-- statement:
--   The Base construction uses the dat e even property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/BaseDataEmbeddingConj.lean#L110-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/BaseDataEmbeddingConj.lean#L110-L111

import Mathlib
import Definitions.hex_c4.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SpreadLe
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_eb.hex_56.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BaseDataEmbeddingConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Mem
open Formalism.BasicNotions NumberField IsDedekindDomain
noncomputable section
open Formalism.L2.Col
open GlobalTheory.Mem.Base
variable (B : Base)

theorem GlobalTheory.Mem.Base.dat_e_even (X : PreX B.toPre) (Ch : Chars B.fields (B.primes X) B.R.m) (j : Fin (B.dat X Ch).R.m) :
    ∃ z : ℤ, ∑ τ, ((B.dat X Ch).W.row τ).e j = 2 * (z : ℚ) := by sorry
