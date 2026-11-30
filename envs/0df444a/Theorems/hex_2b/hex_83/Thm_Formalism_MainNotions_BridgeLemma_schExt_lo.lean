-- Prove2me | Theorems.hex_2b.hex_83.Thm_Formalism_MainNotions_BridgeLemma_schExt_lo
-- name    : Formalism.MainNotions.BridgeLemma.schExt_lo
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:02:41.629135+00:00
-- url     : https://prove2.me/theorems/2b838128-77e3-5094-9882-82311bf8fbbb
-- title:
--   Bridge Lemma: sch Ext lo
-- statement:
--   The Bridge Lemma construction uses the sch Ext lo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/CellSchur.lean#L39-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/CellSchur.lean#L39-L47

import Definitions.hex_bf.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellDef
import Definitions.hex_f9.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellSchur
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.MainNotions.S Matrix
variable {K : Type} [Field K] {n : ℕ}

theorem Formalism.MainNotions.BridgeLemma.schExt_lo (L : Matrix (Fin n) (Fin n) K) (hL : IsLoUni L) (l : Fin n → K) : IsLoUni (schExt L 0 l 1) := by sorry
