-- Prove2me | solution 1 for GlobalTheory.EtC.coindQ_injSec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:35:33.230718+00:00
-- url     : https://prove2.me/submissions/3c870442-0101-4824-a08a-29aaa711dcfe

import Mathlib
import Definitions.hex_d8.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCoinductionAugmentationCompDEqZero
import Definitions.hex_4b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafShortComplexExactIffLocallyStatement
import Definitions.hex_78.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeHomSectionsStatement
import Definitions.hex_76.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCoinductionComplexAugmentationQuasiIso
import Theorems.hex_66.hex_20.Thm_GlobalTheory_EtC_coindQ_gen_bijective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC
variable {R : Type} [CommRing R]
namespace GlobalTheory.EtC
theorem _root_.solution (J : Shv R) (hJ : ∀ P : PSh, Module.Injective (ULift.{1} R) ((free R).obj P ⟶ J))
    (U : Scheme.{0}) : Injective (J.obj.obj (op U)) := by
  have := hJ (yoneda.obj U)
  have hI : Injective (ModuleCat.of (ULift.{1} R) ((free R).obj (yoneda.obj U) ⟶ J)) :=
    Module.injective_object_of_injective_module _ _
  exact Injective.of_iso (LinearEquiv.ofBijective (coindQ_gen J U) (coindQ_gen_bijective J U)).toModuleIso hI
end GlobalTheory.EtC
