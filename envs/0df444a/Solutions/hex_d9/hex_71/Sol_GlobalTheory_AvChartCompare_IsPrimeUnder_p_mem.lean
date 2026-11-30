-- Prove2me | solution 1 for GlobalTheory.AvChartCompare.IsPrimeUnder.p_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:44:18.576051+00:00
-- url     : https://prove2.me/submissions/39ad78ff-63a7-4a46-b3b4-dc48a2b9a6c9

import Mathlib
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_90.hex_25.Def_ReciprocityTheory_DualLattices_ProdDvdOfIso
import Definitions.hex_62.hex_15.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_LieMatrixCoordinates
import Definitions.hex_b4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NotIsUnitNatCastOfIsLocalHom
import Definitions.hex_1c.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DiscriminantGramUnit
import Definitions.hex_73.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsUniqueMaximalAbovePlace
import Definitions.hex_17.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DifferentPowerUnramifiedIff
import Definitions.hex_b7.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_OpExistsEqAdd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open NumberField
open GlobalTheory GlobalTheory.AvChartCompare
open GlobalTheory.IndefiniteRowSideFullHecke.SplitUnramifiedPlaces
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
open GlobalTheory.AvChartCompare.IsPrimeUnder
variable {w : Place p R} {P : Ideal R}
namespace GlobalTheory.AvChartCompare.IsPrimeUnder
theorem _root_.solution (h : IsPrimeUnder w P) : (p : w.Ow) ∈ P.map w.toOw := by
  rw [← map_natCast w.toOw]; exact Ideal.mem_map_of_mem _ h.2.1
end GlobalTheory.AvChartCompare.IsPrimeUnder
