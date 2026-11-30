-- Prove2me | solution 1 for UpperTheory.Gal.crystallineComparison.smoothRed_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:34:42.091168+00:00
-- url     : https://prove2.me/submissions/a9a041cf-3078-4525-b7c7-2829ec6cddca

import Mathlib
import Definitions.hex_2d.hex_c9.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_SameNormBasic
import Definitions.hex_b8.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsReducedOfSmoothOverFieldStatement
import Definitions.hex_7c.hex_9d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_PSmoothRed
import Theorems.hex_cd.hex_99.Thm_P2M_GlobalTheory_T_isReduced_of_smooth_over_field__f558e13e1603


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TensorProduct
open UpperTheory.Gal.crystallineComparison
namespace UpperTheory.Gal.crystallineComparison
theorem _root_.solution :
    SmoothReduced :=
  GlobalTheory.T.isReduced_of_smooth_over_field'
end UpperTheory.Gal.crystallineComparison
