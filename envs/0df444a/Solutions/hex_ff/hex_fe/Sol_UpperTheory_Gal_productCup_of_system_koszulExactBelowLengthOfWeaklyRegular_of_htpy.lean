-- Prove2me | solution 1 for UpperTheory.Gal.productCup_of_system.koszulExactBelowLengthOfWeaklyRegular_of_htpy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T01:40:02.091487+00:00
-- url     : https://prove2.me/submissions/e541bd34-297c-44da-acb0-9bc53a1718a5

import Mathlib
import Definitions.hex_62.hex_57.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_LiftFactorization
import Definitions.hex_56.hex_da.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PlacewiseToOutsideS
import Definitions.hex_25.hex_c3.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_RelativeK1Module
import Definitions.hex_dd.hex_de.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_KoszulExactWeaklyRegular
import Theorems.hex_34.hex_c8.Thm_UpperTheory_Reformulated_B_KoszulComplexHomotopy_koszulExactBelowLengthOfWeaklyRegular_of_htpy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KaehlerDifferential GlobalTheory.CechDR GlobalTheory.PD GlobalTheory.WH GlobalTheory.W1 UpperTheory.Gal.productCup_of_system
open scoped TensorProduct Pointwise
namespace UpperTheory.Gal.productCup_of_system
theorem _root_.solution :
    Htpy → KoszulExactBelowLengthOfWeaklyRegular :=
  _root_.UpperTheory.Reformulated.B.KoszulComplexHomotopy.koszulExactBelowLengthOfWeaklyRegular_of_htpy
end UpperTheory.Gal.productCup_of_system
