-- Prove2me | Theorems.hex_28.hex_df.Thm_Formalism_MainNotions_BridgeLemma_cinv_conj
-- name    : Formalism.MainNotions.BridgeLemma.cinv_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:57:58.957082+00:00
-- url     : https://prove2.me/theorems/28dfac8f-2ffc-40db-9816-caf3c49c563b
-- title:
--   Bridge Lemma: cinv conj
-- statement:
--   The Bridge Lemma construction uses the cinv conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/CellInv.lean#L81-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/CellInv.lean#L81-L85

import Definitions.hex_bf.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellDef
import Definitions.hex_5f.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellInv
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

theorem Formalism.MainNotions.BridgeLemma.cinv_conj {U A : Matrix (Fin n) (Fin n) K} (hU : IsUpUni U) (hA : StrictUp A) :
    StrictUp (U⁻¹ * A * U) ∧ supSum (U⁻¹ * A * U) = supSum A := by sorry
