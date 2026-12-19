-- Prove2me | solution 1 for UpperTheory.Gal.Spc.memFn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T04:41:17.65559+00:00
-- url     : https://prove2.me/submissions/85d73bee-fa9c-4ab6-8898-886ee46ce261

import Mathlib
import Definitions.hex_e7.hex_99.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_ExistsIdempotentHeckeOperatorWithRegularSupportAlt
import Definitions.hex_73.hex_83.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_AlgebraEquivSetup_SeenShapeHolds
import Definitions.hex_51.hex_0e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_MemFn
import Theorems.hex_c2.hex_ab.Thm_UpperTheory_Gal_W2_Seed_memFn_holds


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
    UpperTheory.Gal.Spc.MemFn :=
  UpperTheory.Gal.W2.Seed.memFn_holds
end UpperTheory.Gal.Spc
