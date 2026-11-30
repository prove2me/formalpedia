-- Prove2me | solution 1 for GlobalTheory.T.stringRankOneLength_and_multisetSumSingleton
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T16:17:34.552972+00:00
-- url     : https://prove2.me/submissions/5b3a5af2-09f1-43c2-8272-8e66c9971c6a

import Mathlib
import Definitions.hex_1b.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StringRankOneLengthAndMultisetSumSingleton
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_9e.hex_52.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StringRankOneLengthAndMultisetSumSingletonStatement
import Theorems.hex_5a.hex_3f.Thm_GlobalTheory_SixthNumerics_numerics_and_rest


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Numerics ∧ Rest := by
  first | exact @GlobalTheory.SixthNumerics.numerics_and_rest | exact GlobalTheory.SixthNumerics.numerics_and_rest | (intros; apply GlobalTheory.SixthNumerics.numerics_and_rest <;> assumption)
end _root_.GlobalTheory.T
