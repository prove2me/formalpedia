-- Prove2me | Theorems.hex_17.hex_8c.Thm_Formalism_L2_Col_mem_level_zero_iff_pattern
-- name    : Formalism.L2.Col.mem_level_zero_iff_pattern
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T03:18:50.676797+00:00
-- url     : https://prove2.me/theorems/178c0761-c5a6-5b1d-98d5-3414f1b4e45d
-- title:
--   Col: mem level zero iff pattern
-- statement:
--   The Col construction uses the mem level zero iff pattern property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/SymLevEnt.lean#L244-L274
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/SymLevEnt.lean#L244-L274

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

theorem Formalism.L2.Col.mem_level_zero_iff_pattern {n k rS t : ℕ} (hn : n = k) (M : GL (Fin n) κ) : M ∈ HX κ n k t 0 ↔ ocbXPat k rS 0 t M := by sorry
