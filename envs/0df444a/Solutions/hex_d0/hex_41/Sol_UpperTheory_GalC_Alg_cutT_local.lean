-- Prove2me | solution 1 for UpperTheory.GalC.Alg.cutT_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:40:15.816672+00:00
-- url     : https://prove2.me/submissions/05fc01d8-78ef-4e70-a8d3-1524932bc5c4

import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_dc.hex_76.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_ActEqZeroOfQK

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalC UpperTheory.GalC.Alg
open Formalism.BasicNotions TensorProduct
variable {O X M : Type} [CommRing O] [IsDomain O] [AddCommGroup M] [Module O M]
  (T : Subalgebra O (X → O)) (act : T →ₐ[O] Module.End O M) (S : Set X)
variable [Fintype X] (hs : ∀ x y : X, x ≠ y → ∃ f ∈ T, (f : X → O) x ≠ (f : X → O) y)
include hs
omit hs [Fintype X]
namespace UpperTheory.GalC.Alg
theorem _root_.solution [Nonempty S] [IsLocalRing T] : IsLocalRing (cutT T S) :=
  IsLocalRing.of_surjective' (resT T S).toRingHom (resT_surj T S)
end UpperTheory.GalC.Alg
