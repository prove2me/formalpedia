-- Prove2me | solution 1 for Formalism.MainNotions.DIV.HookProducts.AdmPtTw.S_spanT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T19:51:58.198366+00:00
-- url     : https://prove2.me/submissions/f8a63e0e-c2b3-4e49-a78e-25cc0f58943e

import Mathlib
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Definitions.hex_82.hex_14.Def_Formalism_LocalToGlobal_HilbertRowConditions_RowPin
import Definitions.hex_c1.hex_80.Def_Formalism_SharpRestriction_Divisibility_HookProducts_AdmPtTw
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Ker NumberField
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.HookProducts Formalism.MainNotions.DIV.HookProducts.AdmPtTw
variable {D : D7} {T : TwForms D} {u : D.what₂.Word} {μ : D.what₂.Tup}
namespace Formalism.MainNotions.DIV.HookProducts.AdmPtTw
theorem _root_.solution (i : ℕ) (w : D.what₂.places.Pl) :
    Submodule.span D.what₂.LL ((T.fm u μ).S i w : Set ((T.fm u μ).lat i).V) = ⊤ := by
  rw [eq_top_iff, ← ((T.fm u μ).lat_good i).2.2]
  exact Submodule.span_mono (fun x hx => Submodule.subset_span hx)
end Formalism.MainNotions.DIV.HookProducts.AdmPtTw
