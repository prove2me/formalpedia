-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.twist_substitution_eq_action
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T07:50:25.110326+00:00
-- url     : https://prove2.me/submissions/ec366d2b-de40-4c11-a53b-1119859da5b2

import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
import Definitions.hex_b9.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ComponentsInFiltrationContractionSingle

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable {R R' B B' : Type*} [CommRing R] [CommRing R'] [CommRing B] [CommRing B'] {ι : Type*} {n : ℕ}
  (LL : Letters ι) (S : Set ι)
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution (j : Fin n) :
    twistSub (R := R) LL S j = twistedMatrixSubstitution LL S (coefL R n) (twistMat R n j 1) (twistMat R n j (-1)) := rfl
end Formalism.MainNotions.LemmaBAlt
