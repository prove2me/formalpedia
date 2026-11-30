-- Prove2me | solution 1 for GlobalTheory.MomOne.SmallPt.small_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:03:18.849191+00:00
-- url     : https://prove2.me/submissions/0497f007-8f62-45db-a686-b9f920c520b2

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RingHomPointBijective
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLaws
import Definitions.hex_17.hex_82.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmallPointMultiplicativeCoordinateExistsUnique
import Theorems.hex_a8.hex_4b.Thm_GlobalTheory_MomOne_UW_x_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
noncomputable section
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.SmallPt
variable {q : ℕ} [Fact q.Prime]
variable {M : Mdl q}
namespace GlobalTheory.MomOne.SmallPt
theorem _root_.solution {p l : ℂ} (hl : l ∈ M.L.lattice) (hp : M.Small p) : M.Small (p + l) := by
  unfold Mdl.Small at *
  by_cases hpL : p ∈ M.L.lattice
  · exact Or.inl (add_mem hpL hl)
  · right
    rw [UW.x_add M hl p]
    exact hp.resolve_left hpL
end GlobalTheory.MomOne.SmallPt
