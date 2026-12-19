-- Prove2me | solution 1 for UpperTheory.Gal.Spc.phiEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T04:41:20.287013+00:00
-- url     : https://prove2.me/submissions/2f02b322-3db1-479b-be71-813776f7569d

import Mathlib
import Definitions.hex_e7.hex_99.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_ExistsIdempotentHeckeOperatorWithRegularSupportAlt
import Definitions.hex_73.hex_83.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_AlgebraEquivSetup_SeenShapeHolds
import Definitions.hex_e8.hex_12.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_PhiEx
import Theorems.hex_64.hex_da.Thm_UpperTheory_Gal_W2_Seed_phiEx_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.Gal.Spc
theorem _root_.solution :
    UpperTheory.Gal.Spc.PhiEx :=
  UpperTheory.Gal.W2.Seed.phiEx_holds
end UpperTheory.Gal.Spc
