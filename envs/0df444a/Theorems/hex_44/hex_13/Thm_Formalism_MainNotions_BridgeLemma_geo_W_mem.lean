-- Prove2me | Theorems.hex_44.hex_13.Thm_Formalism_MainNotions_BridgeLemma_geo_W_mem
-- name    : Formalism.MainNotions.BridgeLemma.geo_W_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:10:42.478286+00:00
-- url     : https://prove2.me/theorems/4413af53-7860-5e8a-9c49-7dd6b51b00df
-- title:
--   Bridge Lemma: geo W mem
-- statement:
--   The Bridge Lemma construction uses the geo W mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/CellGeo.lean#L179-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/CellGeo.lean#L179-L188

import Definitions.hex_bf.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellDef
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_55.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellGeo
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
open Formalism.MainNotions.S Formalism.BasicNotions Matrix
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
variable {j : ℕ} (hj : j ≤ r + 1)

theorem Formalism.MainNotions.BridgeLemma.geo_W_mem (F : FlagG S r T) (A : Matrix (Fin j) (Fin j) E) (hA : StrictUp A) (a : Fin j) :
    ∑ b, A b a • F.fvec (Fin.castLE hj b) ∈ F.Xa a.val := by sorry
