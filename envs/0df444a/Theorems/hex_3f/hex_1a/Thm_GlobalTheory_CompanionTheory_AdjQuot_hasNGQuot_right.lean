-- Prove2me | Theorems.hex_3f.hex_1a.Thm_GlobalTheory_CompanionTheory_AdjQuot_hasNGQuot_right
-- name    : GlobalTheory.CompanionTheory.AdjQuot.hasNGQuot_right
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:04:56.56384+00:00
-- url     : https://prove2.me/theorems/3f1a0cf8-1374-53ae-b681-64ff91382d8c
-- title:
--   Adj Quot: has NGQuot right
-- statement:
--   The Adj Quot construction uses the has NGQuot right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdjacentQuotientOfTwoSegment.lean#L234-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdjacentQuotientOfTwoSegment.lean#L234-L240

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

theorem GlobalTheory.CompanionTheory.AdjQuot.hasNGQuot_right (hG : GlobalTheory.BZSeg.GenericProdIff k) {a b c r t N : ℕ} (x : Fin a → IrrGL k)
    (y : Fin b → IrrGL k) (z : Fin c → IrrGL k) (h : List.ofFn z = List.ofFn x ++ List.ofFn y) (ha : a ≠ 0)
    (hx : ∑ i, (x i).1 = r) (hy : ∑ i, (y i).1 = t) (hz : ∑ i, (z i).1 = N) (H : HasNGQuot (prodIrr y hy)) :
    HasNGQuot (prodIrr z hz) := by sorry
