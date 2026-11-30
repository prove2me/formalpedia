-- Prove2me | solution 1 for UpperTheory.V.Pa.Til.map_s
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:36:12.779183+00:00
-- url     : https://prove2.me/submissions/a0490b37-041b-45b8-9da8-eea077188af9

import Definitions.hex_60.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PatchedSupportCompletions
import Definitions.hex_14.hex_e4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PatchingBaseChange_AlgebraMapEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing UpperTheory.V.Alg UpperTheory.V.W
open scoped TensorProduct
open UpperTheory UpperTheory.V UpperTheory.V.Pa
open UpperTheory.V.Pa.Til
variable (O O' R : Type) [CommRing O] [CommRing O'] [Algebra O O'] [CommRing R] [Algebra O R]
variable {O R} {R' : Type} [CommRing R'] [Algebra O R']
namespace UpperTheory.V.Pa.Til
theorem _root_.solution (f : R →ₐ[O] R') : map O' f (s O O' R) = s O O' R' := PowerSeries.map_X _
end UpperTheory.V.Pa.Til
