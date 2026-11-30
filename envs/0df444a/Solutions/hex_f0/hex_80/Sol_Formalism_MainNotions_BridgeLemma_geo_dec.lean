-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.geo_dec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:36:40.731139+00:00
-- url     : https://prove2.me/submissions/e0b08466-9f7c-4797-b496-0f41b981ef0c

import Definitions.hex_bf.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellDef
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_55.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellGeo
import Theorems.hex_a6.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_geo_Y_apply
import Theorems.hex_2f.hex_be.Thm_Formalism_MainNotions_BridgeLemma_geo_repr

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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E} {j : ℕ}
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (F : FlagG S r T) (F' : FlagG S r T') (hj : j ≤ r + 1) (A A' : Matrix (Fin j) (Fin j) E)
    (h : IsUnit (geoGram (geoV F F' hj)).det) :
    GeoDec F F' hj A A' (geoY (geoV F F' hj) (geoW F F' hj A A')) := by
  unfold GeoDec
  intro y
  refine ⟨fun a => geoC (geoV F F' hj) (Sum.inl a) y, fun a => geoC (geoV F F' hj) (Sum.inr a) y, ?_, ?_, ?_⟩
  · have e := geo_Y_apply (geoV F F' hj) (geoW F F' hj A A') y
    rw [Fintype.sum_sum_type] at e
    exact e
  · intro a
    have e := geo_repr (geoV F F' hj) h (Sum.inl a) y
    rw [Fintype.sum_sum_type] at e
    exact e
  · intro a
    have e := geo_repr (geoV F F' hj) h (Sum.inr a) y
    rw [Fintype.sum_sum_type, add_comm] at e
    exact e
end Formalism.MainNotions.BridgeLemma
