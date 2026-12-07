-- Prove2me | solution 2 for UpperTheory.V.Pa.Til.algebraMap_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:26:52.760779+00:00
-- url     : https://prove2.me/submissions/a93b997c-0f9d-4ccf-b31a-00d5d6df1bc1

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
theorem solution : algebraMap R (Til O O' R) = ι O O' R := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
