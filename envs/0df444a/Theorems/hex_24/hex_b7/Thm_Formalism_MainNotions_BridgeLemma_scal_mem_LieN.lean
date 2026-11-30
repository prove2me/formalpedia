-- Prove2me | Theorems.hex_24.hex_b7.Thm_Formalism_MainNotions_BridgeLemma_scal_mem_LieN
-- name    : Formalism.MainNotions.BridgeLemma.scal_mem_LieN
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:03:55.93888+00:00
-- url     : https://prove2.me/theorems/24b70bdb-8e3d-5a0d-aa03-76ff26900d68
-- title:
--   Bridge Lemma: scal mem Lie N
-- statement:
--   The Bridge Lemma construction uses the scal mem Lie N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/IdScal.lean#L60-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/IdScal.lean#L60-L71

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

theorem Formalism.MainNotions.BridgeLemma.scal_mem_LieN (F : FlagG S r T) (i : Fin r) (v : S.V) (hv : ∀ x ∈ F.Xa (i.val + 1), S.hT v x = 0) :
    xv S (F.e i) v ∈ F.LieN := by sorry
