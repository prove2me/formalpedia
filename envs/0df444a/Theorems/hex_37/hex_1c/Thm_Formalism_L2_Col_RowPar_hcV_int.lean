-- Prove2me | Theorems.hex_37.hex_1c.Thm_Formalism_L2_Col_RowPar_hcV_int
-- name    : Formalism.L2.Col.RowPar.hcV_int
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T05:31:13.666156+00:00
-- url     : https://prove2.me/theorems/371c0771-22eb-59c6-9e11-0735de8f45ca
-- title:
--   Row Par: hc V int
-- statement:
--   The Row Par construction uses the hc V int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseLemmas.lean#L379-L390
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseLemmas.lean#L379-L390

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

theorem Formalism.L2.Col.RowPar.hcV_int (j n : ℕ) : ∃ z : ℤ, (of P).hcV j n = z := by sorry
