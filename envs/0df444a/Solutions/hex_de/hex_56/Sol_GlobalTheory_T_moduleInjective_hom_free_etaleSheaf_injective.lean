-- Prove2me | solution 1 for GlobalTheory.T.moduleInjective_hom_free_etaleSheaf_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:27:40.590383+00:00
-- url     : https://prove2.me/submissions/7da2ab35-5c7e-4d0c-a618-f46a0a652e18

import Mathlib
import Definitions.hex_38.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModuleInjectiveHomFreeEtaleSheafInjective
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_47.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModuleInjectiveHomFreeEtaleSheafInjectiveStatement
import Theorems.hex_68.hex_95.Thm_GlobalTheory_EtC_HomInj_hom_free_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (J : Shv R) [Injective J] (P : PSh), Module.Injective (ULift.{1} R) ((free R).obj P ⟶ J) := by
  first | exact @GlobalTheory.EtC.HomInj.hom_free_injective | exact GlobalTheory.EtC.HomInj.hom_free_injective | (intros; apply GlobalTheory.EtC.HomInj.hom_free_injective <;> assumption)
end _root_.GlobalTheory.T
