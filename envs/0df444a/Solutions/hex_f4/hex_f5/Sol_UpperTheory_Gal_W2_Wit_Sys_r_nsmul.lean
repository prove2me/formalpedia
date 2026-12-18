-- Prove2me | solution 1 for UpperTheory.Gal.W2.Wit.Sys.r_nsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-17T23:00:37.177137+00:00
-- url     : https://prove2.me/submissions/c8e492cc-dc2c-4f3a-9beb-1ffa12c660d2

import Definitions.hex_50.hex_20.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_WitSys
import Definitions.hex_e1.hex_3c.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_PLatticeSaturatedAndCofinite
import Definitions.hex_7e.hex_92.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_IntegralUnitCongrCoprimeIntMod
import Definitions.hex_71.hex_9e.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_FiniteFreeOfBoundedDenominatorsLattice
import Definitions.hex_c6.hex_ec.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_ExistsDenominatorOfLattice
import Definitions.hex_0b.hex_a7.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_LatticeSaturatedAtPAndPrimeToP
import Definitions.hex_a9.hex_a1.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_ExistsDivOfREqSmulCompletedLattice
import Definitions.hex_0e.hex_f2.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_ExistsIntBilinFormOfScaledForm
import Definitions.hex_82.hex_8e.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_ScaledFormCongrModNOfUnitCongr
import Definitions.hex_10.hex_fd.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_ExistsPrimeToPMultipleInRangeOfBilinForm
import Definitions.hex_8e.hex_55.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_ExistsLatticeLiftCongrModCoprime
import Definitions.hex_64.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeVectorEqNsmulOfAdelicNsmul
import Definitions.hex_44.hex_b4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_WitMain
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
open UpperTheory UpperTheory.Gal UpperTheory.Gal.W2 UpperTheory.Gal.W2.Wit UpperTheory.Gal.W2.Wit.Sys
variable {p : ℕ} [Fact p.Prime] {D : Datum p} (X : Sys D)
namespace UpperTheory.Gal.W2.Wit.Sys
theorem _root_.solution (n : ℕ) (w : VQ D) : X.r (n • w) = n • X.r w := map_nsmul X.r n w
end UpperTheory.Gal.W2.Wit.Sys
