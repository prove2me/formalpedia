-- Prove2me | solution 1 for UpperTheory.TP.K.tLiftK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T02:43:41.816854+00:00
-- url     : https://prove2.me/submissions/e1e3bd32-0f11-43b5-a37b-ccf6ebb6ef43

import Definitions.hex_4e.hex_0a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_TPGHolds
import Definitions.hex_87.hex_89.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_TLiftK
import Definitions.hex_75.hex_0f.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_TLiftK
import Theorems.hex_6c.hex_82.Thm_UpperTheory_TP_tLift_holds_k


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.TP.K
theorem _root_.solution : UpperTheory.TP.TLiftK :=
  UpperTheory.TP.tLift_holds_k
end UpperTheory.TP.K
