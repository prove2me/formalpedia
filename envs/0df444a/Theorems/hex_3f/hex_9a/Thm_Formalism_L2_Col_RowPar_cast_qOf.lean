-- Prove2me | Theorems.hex_3f.hex_9a.Thm_Formalism_L2_Col_RowPar_cast_qOf
-- name    : Formalism.L2.Col.RowPar.cast_qOf
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T05:30:58.666227+00:00
-- url     : https://prove2.me/theorems/3f9a4bf6-96dd-5507-8641-8de2662ab258
-- title:
--   Row Par: cast q Of
-- statement:
--   The Row Par construction uses the cast q Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseLemmas.lean#L302-L304
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseLemmas.lean#L302-L304

import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions
open Formalism.L2.Col.RowPar
variable {R : Ranks} (P : HCParam R)

theorem Formalism.L2.Col.RowPar.cast_qOf {j : ℕ} (h2 : j ≤ R.m) : (qOf R j : ℚ) = (R.m : ℚ) - j := by sorry
