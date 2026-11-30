-- Prove2me | solution 1 for P2M_UpperTheory_V_Pa_Til_map___259b07877a85
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T23:01:35.918434+00:00
-- url     : https://prove2.me/submissions/b90f7d96-108f-4c2f-9c02-86d6d632ee2a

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
theorem _root_.solution (f : R →ₐ[O] R') (a : R) : map O' f (ι O O' R a) = ι O O' R' (f a) := by
  show PowerSeries.map _ (PowerSeries.C _) = PowerSeries.C _
  rw [PowerSeries.map_C]
  rfl
end UpperTheory.V.Pa.Til
