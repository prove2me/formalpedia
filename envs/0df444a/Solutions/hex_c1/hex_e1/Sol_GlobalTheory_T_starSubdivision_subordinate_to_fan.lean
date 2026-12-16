-- Prove2me | solution 1 for GlobalTheory.T.starSubdivision_subordinate_to_fan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T04:41:40.557487+00:00
-- url     : https://prove2.me/submissions/3650ac18-daf4-479a-a35b-2cb33a19e5a5

import Mathlib
import Definitions.hex_ef.hex_05.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarSubdivisionSubordinateToFan
import Mathlib
import Definitions.hex_b8.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthToFunNonneg
import Definitions.hex_70.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarSubdivisionSubordinateToFanStatement

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O : Type) [CommRing O] (bar : O → O) (q : ℕ) (ψ w ψ' : InvFun O), IsStarOf bar q ψ w ψ' → Subordinate bar q ψ' ψ := by
  first | exact @GlobalTheory.PolFan.subordinate_of_isStarOf | exact GlobalTheory.PolFan.subordinate_of_isStarOf | (intros; apply GlobalTheory.PolFan.subordinate_of_isStarOf <;> assumption)
end _root_.GlobalTheory.T
