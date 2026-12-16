-- Prove2me | solution 1 for GlobalTheory.T.exists_invariant_carrierDim_polyFan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T16:59:14.477266+00:00
-- url     : https://prove2.me/submissions/35e0b8da-3bee-4e5a-95ae-bc84bcc713a8

import Mathlib
import Definitions.hex_57.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInvariantCarrierDimPolyFan
import Mathlib
import Definitions.hex_9c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBaryStageStart
import Definitions.hex_20.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInvariantCarrierDimPolyFanStatement
import Theorems.hex_af.hex_6c.Thm_GlobalTheory_PolFan_CarDim_exists_isCarrierDim
import Theorems.hex_7a.hex_d3.Thm_GlobalTheory_TUniq_MapBy_lab


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (q : ℕ) (ψ : InvFun (𝓞 E)), (∀ (X : Type) [AddCommGroup X] [Module (𝓞 E) X] [Module.Finite (𝓞 E) X] [Module.Projective (𝓞 E) X], Dominates H.bar X) → IsPolyFan H.bar q ψ → IsTwInv H ψ → ∃ lab : InvFun (𝓞 E), IsTwInv H lab ∧ IsCarrierDim H.bar q ψ lab := by
  first | exact @GlobalTheory.PolFan.CarDim.exists_isCarrierDim | exact GlobalTheory.PolFan.CarDim.exists_isCarrierDim | (intros; apply GlobalTheory.PolFan.CarDim.exists_isCarrierDim <;> assumption)
end _root_.GlobalTheory.T
