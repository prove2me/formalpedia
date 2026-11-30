-- Prove2me | solution 1 for GlobalTheory.T.continuous_placeExtensionByZero_tensor_of_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:04:06.294127+00:00
-- url     : https://prove2.me/submissions/0cc6a2ec-595b-4aac-b771-d3779a5d4a37

import Mathlib
import Definitions.hex_b0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousPlaceExtensionByZeroTensorOfPlace
import Mathlib
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_5a.hex_1f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_PlaneStrongApproxGeneratorImports
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
import Definitions.hex_d6.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureDivMem
import Definitions.hex_b8.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousPlaceExtensionByZeroTensorOfPlaceStatement
import Theorems.hex_fe.hex_a8.Thm_GlobalTheory_CompanionTheory_SaGen_ExtZero_continuous_iB_place


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published
open scoped TensorProduct Pointwise
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F E K : Type} [Field F] [NumberField F] [Field E] [Algebra F E] [FiniteDimensional F E] [Field K] [Algebra F K] [TopologicalSpace K] [IsTopologicalRing K] (P : GlobalTheory.CompanionTheory.SaGen.PlaceMap F K), Continuous (GlobalTheory.CompanionTheory.SaGen.iB (E := E) P) := by
  first | exact @GlobalTheory.CompanionTheory.SaGen.ExtZero.continuous_iB_place | exact GlobalTheory.CompanionTheory.SaGen.ExtZero.continuous_iB_place | (intros; apply GlobalTheory.CompanionTheory.SaGen.ExtZero.continuous_iB_place <;> assumption)
end _root_.GlobalTheory.T
