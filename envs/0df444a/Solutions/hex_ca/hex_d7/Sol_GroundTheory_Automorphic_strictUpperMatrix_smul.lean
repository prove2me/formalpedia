-- Prove2me | solution 1 for GroundTheory.Automorphic.strictUpperMatrix_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:41:03.777103+00:00
-- url     : https://prove2.me/submissions/47fc791d-cf13-47ab-b5d5-df1dd4aa2ed3

import Mathlib
import Definitions.hex_43.hex_55.Def_GroundTheory_AutomorphicForms_RealGroups
import Definitions.hex_56.hex_d8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_StrictlyUpperRank
import Definitions.hex_d5.hex_74.Def_GroundTheory_AutomorphicForms_RealIwasawaSubgroups
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply



set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open Matrix Set
open scoped ComplexOrder NNReal
set_option linter.unusedSectionVars false
variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [LinearOrder n]
namespace GroundTheory.Automorphic
theorem _root_.solution (c : 𝕜) (v : StrictUpperIndex n → 𝕜) :
    strictUpperMatrix (c • v) = c • strictUpperMatrix v := by
  ext i j
  by_cases h : i < j <;> simp [strictUpperMatrix_apply, h]
end GroundTheory.Automorphic
