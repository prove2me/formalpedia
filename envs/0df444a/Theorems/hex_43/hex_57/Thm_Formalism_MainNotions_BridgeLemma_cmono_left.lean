-- Prove2me | Theorems.hex_43.hex_57.Thm_Formalism_MainNotions_BridgeLemma_cmono_left
-- name    : Formalism.MainNotions.BridgeLemma.cmono_left
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:10:57.373129+00:00
-- url     : https://prove2.me/theorems/4357e948-8707-48a8-8204-fd8abe2265c6
-- title:
--   Bridge Lemma: cmono left
-- statement:
--   The Bridge Lemma construction uses the cmono left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/CellMono.lean#L47-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/CellMono.lean#L47-L62

import Definitions.hex_bf.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellDef
import Definitions.hex_79.hex_5a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellMono
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono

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

theorem Formalism.MainNotions.BridgeLemma.cmono_left [StarRing K] (σ : Fin n → Fin n) (t : Fin n → K) (hσ : Function.Injective σ) (b : Fin n) (q : Fin n)
    (y : K) (i j : Fin n) :
    ((cmonoE (σ b) q y)ᴴ * mono σ t) i j = if i = q ∧ j = b then star y * t b else 0 := by sorry
