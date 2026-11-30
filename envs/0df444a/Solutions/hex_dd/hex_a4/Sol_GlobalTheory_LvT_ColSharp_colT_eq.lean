-- Prove2me | solution 1 for GlobalTheory.LvT.ColSharp.colT_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:50:44.260259+00:00
-- url     : https://prove2.me/submissions/3117efd9-1e58-4e39-ad65-43c45e24d48d

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_fb.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfStability
import Theorems.hex_47.hex_5c.Thm_GlobalTheory_LvT_ColSharp_colUp_eq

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
open GlobalTheory.LvT.ColSharp
variable {D : D7} {u : D.what₂.Word} (X : Ch D u)
namespace GlobalTheory.LvT.ColSharp
theorem _root_.solution (φ : Fn X 0) : colT X φ = colUp X D.R.m φ := (colUp_eq X _ φ).symm
end GlobalTheory.LvT.ColSharp
