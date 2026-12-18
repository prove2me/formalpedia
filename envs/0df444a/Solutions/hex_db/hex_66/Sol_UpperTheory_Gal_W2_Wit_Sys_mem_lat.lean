-- Prove2me | solution 1 for UpperTheory.Gal.W2.Wit.Sys.mem_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:01:07.435785+00:00
-- url     : https://prove2.me/submissions/c9d706c6-3047-406e-8f7a-e2cac5df5502

import Definitions.hex_b7.hex_46.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_IsCoordA
import Definitions.hex_00.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimilitudeActionAdelicLattice
import Definitions.hex_1a.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoprimeNsmulEndomorphismPreservesCompletio
import Definitions.hex_a7.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCompletionEqLatticeVectorAddNsmul
import Definitions.hex_d7.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntDvdOfEqNatMulIntegralAdeleAwayFromP
import Definitions.hex_50.hex_20.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_WitSys
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open GlobalTheory GlobalTheory.PELU GlobalTheory.UPel.HT GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKGeo
open scoped TensorProduct
open UpperTheory UpperTheory.Gal UpperTheory.Gal.W2 UpperTheory.Gal.W2.Wit
variable {p : ℕ} [Fact p.Prime]
open UpperTheory.Gal.W2.Wit.Sys
variable {D : Datum p} (X : Sys D)
namespace UpperTheory.Gal.W2.Wit.Sys
theorem _root_.solution {w : VQ D} : w ∈ X.lat ↔ w ∈ X.M ∧ X.r w ∈ LaHat D := Iff.rfl
end UpperTheory.Gal.W2.Wit.Sys
