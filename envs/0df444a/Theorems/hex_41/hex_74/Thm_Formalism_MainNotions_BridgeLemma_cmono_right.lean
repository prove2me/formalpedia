-- Prove2me | Theorems.hex_41.hex_74.Thm_Formalism_MainNotions_BridgeLemma_cmono_right
-- name    : Formalism.MainNotions.BridgeLemma.cmono_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:53:46.721483+00:00
-- url     : https://prove2.me/theorems/41741c56-3247-53d5-b082-61d8e25a086a
-- title:
--   Bridge Lemma: cmono right
-- statement:
--   The Bridge Lemma construction uses the cmono right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/CellMono.lean#L64-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/CellMono.lean#L64-L77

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

theorem Formalism.MainNotions.BridgeLemma.cmono_right (σ : Fin n → Fin n) (t : Fin n → K) (c b : Fin n) (x : K) (i j : Fin n) :
    (mono σ t * cmonoE c b x) i j = if i = σ c ∧ j = b then t c * x else 0 := by sorry
