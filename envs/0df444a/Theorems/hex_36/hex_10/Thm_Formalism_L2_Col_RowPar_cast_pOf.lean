-- Prove2me | Theorems.hex_36.hex_10.Thm_Formalism_L2_Col_RowPar_cast_pOf
-- name    : Formalism.L2.Col.RowPar.cast_pOf
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T05:30:52.190868+00:00
-- url     : https://prove2.me/theorems/36101a56-1791-50ad-ba94-c7bedff9fe4a
-- title:
--   Row Par: cast p Of
-- statement:
--   The Row Par construction uses the cast p Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseLemmas.lean#L296-L300
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseLemmas.lean#L296-L300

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

theorem Formalism.L2.Col.RowPar.cast_pOf {j : ℕ} (h1 : 1 ≤ j) : (pOf R j : ℚ) = (R.k : ℚ) + j - 1 := by sorry
