-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Relay.module_flat_of_flat_and_fibre_flat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:44:01.472718+00:00
-- url     : https://prove2.me/submissions/04ac2d46-a9d3-4871-8515-2d0ef6e06a18

import Mathlib
import Definitions.hex_60.hex_58.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_PfibRing
import Definitions.hex_69.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ModuleFlatOfFlatAndFibreFlat
import Theorems.hex_af.hex_e0.Thm_PositivityTheory_HtPt_Pfib_fibre_crit_ring


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.CompanionTheory.Relay
theorem _root_.solution : ∀ (R A B : Type) [CommRing R] [CommRing A] [CommRing B] [IsLocalRing R] [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing R] [IsNoetherianRing A] [IsNoetherianRing B] [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B] [IsLocalHom (algebraMap R A)] [IsLocalHom (algebraMap A B)], Module.Flat R B → (Algebra.TensorProduct.map (AlgHom.id R (IsLocalRing.ResidueField R)) (IsScalarTower.toAlgHom R A B)).toRingHom.Flat → Module.Flat A B := by
  first | exact @PositivityTheory.HtPt.Pfib.fibre_crit_ring | exact PositivityTheory.HtPt.Pfib.fibre_crit_ring
end _root_.GlobalTheory.CompanionTheory.Relay
