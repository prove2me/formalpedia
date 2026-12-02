-- Prove2me | solution 1 for GlobalTheory.T.cohomologyContinuousOnCone_of_whisker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T10:27:51.994174+00:00
-- url     : https://prove2.me/submissions/fcdf7cfc-90d1-434e-8758-5211f8cd6d3a

import Mathlib
import Definitions.hex_34.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CohomologyContinuousOnConeOfWhisker
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_5f.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CohomologyContinuousOnConeOfWhiskerStatement
import Theorems.hex_6f.hex_7e.Thm_GlobalTheory_EtC_contCone_of_whisker


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (F : Shv R) (I : Type) [SmallCategory I] [IsCofiltered I] (I' : Type) [SmallCategory I'] [IsCofiltered I'] (L : I' ⥤ I) (G : I ⥤ Spc) (c : Cone G), (∀ i, ∃ i', Nonempty (L.obj i' ⟶ i)) → ContCone R F (c.whisker L) → ContCone R F c := by
  first | (exact @GlobalTheory.EtC.contCone_of_whisker) | (exact GlobalTheory.EtC.contCone_of_whisker) | (intros; apply GlobalTheory.EtC.contCone_of_whisker  <;> assumption)
end _root_.GlobalTheory.T
