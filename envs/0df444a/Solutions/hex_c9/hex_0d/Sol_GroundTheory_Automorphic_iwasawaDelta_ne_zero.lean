-- Prove2me | solution 1 for GroundTheory.Automorphic.iwasawaDelta_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T14:59:10.869794+00:00
-- url     : https://prove2.me/submissions/efc68a39-cc93-411e-91ae-a0e56c9f8de8

import Mathlib
import Definitions.hex_43.hex_55.Def_GroundTheory_AutomorphicForms_RealGroups
import Definitions.hex_56.hex_d8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_StrictlyUpperRank
import Definitions.hex_d5.hex_74.Def_GroundTheory_AutomorphicForms_RealIwasawaSubgroups

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open Matrix Set
open scoped ComplexOrder NNReal
set_option linter.unusedSectionVars false
variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [LinearOrder n]
namespace GroundTheory.Automorphic
theorem _root_.solution {g : GL n 𝕜} (hg : g ∈ upperPosSubgroup n 𝕜) :
    iwasawaDelta g ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun p _ => pow_ne_zero _ (div_ne_zero ?_ ?_)
  · exact nnnorm_ne_zero_iff.2 (hg.2 _).ne'
  · exact nnnorm_ne_zero_iff.2 (hg.2 _).ne'
end GroundTheory.Automorphic
