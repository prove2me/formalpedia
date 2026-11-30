-- Prove2me | Theorems.hex_21.hex_04.Thm_Formalism_MainNotions_BridgeLemma_scal_xv_skew
-- name    : Formalism.MainNotions.BridgeLemma.scal_xv_skew
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:03:58.873317+00:00
-- url     : https://prove2.me/theorems/21048cd0-b6ae-59d2-979b-b7249622eb56
-- title:
--   Bridge Lemma: scal xv skew
-- statement:
--   The Bridge Lemma construction uses the scal xv skew property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/IdScal.lean#L49-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/IdScal.lean#L49-L53

import Definitions.hex_18.hex_d3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_UnitriangularFrameLift
import Definitions.hex_52.hex_b0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdScal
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
open Formalism.MainNotions.S Formalism.BasicNotions Formalism.MainNotions.S.Lat Formalism.MainNotions.LatticeGluingRadicals Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}

theorem Formalism.MainNotions.BridgeLemma.scal_xv_skew (x v : S.V) : xv S x v ∈ LieU S := by sorry
