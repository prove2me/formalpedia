-- Prove2me | solution 1 for GlobalTheory.RestrMeas.monotone_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:41:17.197707+00:00
-- url     : https://prove2.me/submissions/d66e79ad-3cff-419f-90e7-b4c901883de3

import Mathlib
import Definitions.hex_e7.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRestrictedProdFinAwayIffIsProdMeasureFinAway
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory MeasureTheory.Measure Filter Set Topology
open scoped ENNReal
open GlobalTheory GlobalTheory.RestrMeas
variable {X W V : Type} {Ya : W → Type} {Yf : V → Type} {pa : ∀ w, X → Ya w} {pf : ∀ v, X → Yf v}
  {K : ∀ v, Set (Yf v)}
namespace GlobalTheory.RestrMeas
theorem _root_.solution : Monotone fun S : Finset V => {x | ∀ v ∉ S, pf v x ∈ K v} :=
  fun _ _ h _ hx v hv => hx v fun h' => hv (h h')
end GlobalTheory.RestrMeas
