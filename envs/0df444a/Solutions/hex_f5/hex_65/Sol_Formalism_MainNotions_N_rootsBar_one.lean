-- Prove2me | solution 1 for Formalism.MainNotions.N.rootsBar_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T20:03:08.532507+00:00
-- url     : https://prove2.me/submissions/79a6d24a-cf8c-4d6d-8a9d-6e833131a87e

import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_ad.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_ArchimedeanSignatureMatchingOfJointCond

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open NumberField IsDedekindDomain
variable {g : ℕ} [Fact g.Prime]
namespace Formalism.MainNotions.N
theorem _root_.solution : Formalism.CyclotomicNorms.rootsBar (1 : (ZMod g)[X]) = 0 := by
  unfold Formalism.CyclotomicNorms.rootsBar
  rw [Polynomial.map_one, Polynomial.roots_one]
  rfl
end Formalism.MainNotions.N
