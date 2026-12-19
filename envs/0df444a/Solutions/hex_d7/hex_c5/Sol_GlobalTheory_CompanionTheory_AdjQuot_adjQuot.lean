-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AdjQuot.adjQuot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T08:37:51.268482+00:00
-- url     : https://prove2.me/submissions/a674c424-c0a4-4c5e-93d0-f7514f30aa16

import Mathlib
import Definitions.hex_79.hex_6d.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_SegmentCuspLines_ProdIrrFiniteLength
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_70.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParabolicInductionInStagesProductOfProducts
import Definitions.hex_2d.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParabolicInductionPreservesSubquotient
import Definitions.hex_74.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIrreducibleSubquotientTwoBlockConstituents
import Definitions.hex_ae.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIrreducibleSecondFactorOfIrreducibleProduct
import Definitions.hex_32.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NontrivialTwJacquetOfSurjective
import Definitions.hex_70.hex_12.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_EqZeroOfCompAt
import Definitions.hex_85.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdjacentQuotientOfTwoSegment
import Theorems.hex_ab.hex_ad.Thm_GlobalTheory_CompanionTheory_AdjQuot_hasNGQuot_of_pair

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.SplitWeil GlobalTheory.ProdReorder
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdjQuot
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.AdjQuot
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k],
    GlobalTheory.BZSeg.TwoSegNonGenQuot k → GlobalTheory.BZSeg.GenericProdIff k → GlobalTheory.BZSeg.AdjQuot k := by
  intro k _ _ _ _ hT hG h N Δ x hd j hj hL hP
  have hM := hT (Δ ⟨j, by omega⟩) (Δ ⟨j + 1, hj⟩) (x ⟨j, by omega⟩) (x ⟨j + 1, hj⟩) _ rfl hP (hL _) (hL _)
  exact hasNGQuot_of_pair hG x hd j hj _ rfl rfl hM
end GlobalTheory.CompanionTheory.AdjQuot
