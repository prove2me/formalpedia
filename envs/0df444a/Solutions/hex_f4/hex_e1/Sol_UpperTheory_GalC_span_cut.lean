-- Prove2me | solution 1 for UpperTheory.GalC.span_cut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:18:15.329028+00:00
-- url     : https://prove2.me/submissions/dce4e912-1dd1-46d1-b5d9-82474f9807d8

import Definitions.hex_dc.hex_76.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_ActEqZeroOfQK
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_40.hex_c6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_InCongruenceModuleJeReCutTOfRestrict
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalC
open GlobalTheory.IndefiniteRowSideFullHecke.CongruenceModuleMatrices Formalism Formalism.BasicNotions Formalism.MainNotions.N UpperTheory.GalC.Alg
variable {A X Γ : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Group Γ] {n r : ℕ}
  {T : Subalgebra A (X → A)} (S : Set X) {rep : X → (Γ →* GL (Fin n) A)}
namespace UpperTheory.GalC
theorem _root_.solution {O : Type} [CommRing O] [IsDomain O] [Algebra A O] {TO : Subalgebra O (X → O)}
    (h : Subalgebra.toSubmodule TO = Submodule.span O ((fun f : X → A => fun x => algebraMap A O (f x)) '' (T : Set _))) :
    Subalgebra.toSubmodule (cutT TO S) =
      Submodule.span O ((fun f : S → A => fun x => algebraMap A O (f x)) '' (cutT T S : Set _)) := by
  have e1 : Subalgebra.toSubmodule (cutT TO S) = (Subalgebra.toSubmodule TO).map (resA O S).toLinearMap :=
    Subalgebra.map_toSubmodule
  rw [e1, h, Submodule.map_span, cutT, Subalgebra.coe_map, ← Set.image_comp, ← Set.image_comp]
  rfl
end UpperTheory.GalC
