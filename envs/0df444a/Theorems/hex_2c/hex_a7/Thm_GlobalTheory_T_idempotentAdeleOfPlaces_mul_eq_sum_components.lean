-- Prove2me | Theorems.hex_2c.hex_a7.Thm_GlobalTheory_T_idempotentAdeleOfPlaces_mul_eq_sum_components
-- name    : GlobalTheory.T.idempotentAdeleOfPlaces_mul_eq_sum_components
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:40:04.447245+00:00
-- url     : https://prove2.me/theorems/2ca7814f-2a9e-5340-a357-4751dd269ccc
-- title:
--   T: idempotent Adele Of Places mul eq sum components
-- statement:
--   The T construction uses the idempotent Adele Of Places mul eq sum components property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdempotentAdeleOfPlacesMulEqSumComponentsStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdempotentAdeleOfPlacesMulEqSumComponentsStatement.lean#L11-L12

import Mathlib
import Definitions.hex_8e.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentAdeleOfPlacesMulEqSumComponents
import Mathlib
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_5a.hex_1f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_PlaneStrongApproxGeneratorImports
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
import Definitions.hex_d6.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureDivMem
import Definitions.hex_77.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentAdeleOfPlacesMulEqSumComponentsStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem GlobalTheory.T.idempotentAdeleOfPlaces_mul_eq_sum_components : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] (S₁ : Finset (InfinitePlace F)) (S₂ : Finset (HeightOneSpectrum (𝓞 F))) (ε : AF F), IsPlacesIdem S₁ S₂ ε → ∀ a : AF F ⊗[F] E, algebraMap (AF F) (AF F ⊗[F] E) ε * a = ∑ w ∈ S₁, GlobalTheory.CompanionTheory.SaGen.iB (GlobalTheory.CompanionTheory.SaGen.placeMapInf w) (Algebra.TensorProduct.map (GlobalTheory.CompanionTheory.SaGen.placeMapInf w).proj (AlgHom.id F E) a) + ∑ v ∈ S₂, GlobalTheory.CompanionTheory.SaGen.iB (GlobalTheory.CompanionTheory.SaGen.placeMapFin v) (Algebra.TensorProduct.map (GlobalTheory.CompanionTheory.SaGen.placeMapFin v).proj (AlgHom.id F E) a) := by sorry
