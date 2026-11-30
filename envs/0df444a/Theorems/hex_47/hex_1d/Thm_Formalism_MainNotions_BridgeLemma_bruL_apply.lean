-- Prove2me | Theorems.hex_47.hex_1d.Thm_Formalism_MainNotions_BridgeLemma_bruL_apply
-- name    : Formalism.MainNotions.BridgeLemma.bruL_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:53:29.800865+00:00
-- url     : https://prove2.me/theorems/471d68ba-8e03-5266-8308-1b2d0ef02617
-- title:
--   Bridge Lemma: bru L apply
-- statement:
--   The Bridge Lemma construction uses the bru L apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/CellBru.lean#L47-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/CellBru.lean#L47-L48

import Definitions.hex_bf.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellDef
import Definitions.hex_23.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUpUniMul
import Definitions.hex_3b.hex_6c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellBru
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

theorem Formalism.MainNotions.BridgeLemma.bruL_apply (u : Fin n → K) (p a k : Fin n) :
    bruL u p a k = (if a = k then 1 else 0) + u a * (if k = p then 1 else 0) := by sorry
