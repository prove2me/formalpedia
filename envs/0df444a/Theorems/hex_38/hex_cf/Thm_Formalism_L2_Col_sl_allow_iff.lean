-- Prove2me | Theorems.hex_38.hex_cf.Thm_Formalism_L2_Col_sl_allow_iff
-- name    : Formalism.L2.Col.sl_allow_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T03:16:00.998954+00:00
-- url     : https://prove2.me/theorems/38cf2726-487e-5f04-a3bf-43cce877104d
-- title:
--   Col: sl allow iff
-- statement:
--   The Col construction uses the sl allow iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/SymLevEnt.lean#L160-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/SymLevEnt.lean#L160-L164

import Mathlib
import Definitions.hex_d0.hex_25.Def_Formalism_LocalToGlobal_Columns_OcbLevIsSym
import Definitions.hex_ab.hex_e3.Def_Formalism_LocalToGlobal_Columns_RecLevelSymF
import Definitions.hex_c9.hex_43.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_SymLevEnt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {κ : Type} [CommRing κ]

theorem Formalism.L2.Col.sl_allow_iff {k rS j t c p p' : ℕ} (hc : c + j = 2 * rS + 1) (hne : p ≠ p') :
    slAllowY k rS (k + j + c) t (if p < k then p else p + c) (if p' < k then p' else p' + c) ↔ ocbXAllow k rS j t p p' := by sorry
