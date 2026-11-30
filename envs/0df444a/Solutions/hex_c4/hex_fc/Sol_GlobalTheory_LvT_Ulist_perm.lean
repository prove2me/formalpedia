-- Prove2me | solution 1 for GlobalTheory.LvT.Ulist_perm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:37:39.576817+00:00
-- url     : https://prove2.me/submissions/dd72edb4-dfb0-451f-a0d0-50f06b40b492

import Mathlib
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_b6.hex_ab.Def_Formalism_LocalRingCardinality_DataKerP
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_d2.hex_74.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LevelChainSharpColumnValuationOwnChainIff
import Theorems.hex_a7.hex_29.Thm_GlobalTheory_LvT_Ulist_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT
open Formalism.BasicNotions Classical NumberField
open Formalism.MainNotions.product_first_zeroth_parts (Ow tops wsum ten blk nfAll CSpan IntSpan Nm_succ wSh cTw)
variable {D : D7} {u : D.what₂.Word} (X : Ch D u)
variable {X}
namespace GlobalTheory.LvT
theorem _root_.solution (h : UComm X) {l l' : List X.A.vT} (p : l.Perm l') {φ : Fn X 0} (hφ : φ ∈ X.fm.Fi 0) :
    Ulist X l φ = Ulist X l' φ := by
  induction p with
  | nil => rfl
  | cons v _ ih => exact congrArg (Uop X 0 v) ih
  | swap v v' l =>
    by_cases hv : v' = v
    · subst hv; rfl
    · exact h.2 v' v hv _ (Ulist_mem h l hφ)
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
end GlobalTheory.LvT
