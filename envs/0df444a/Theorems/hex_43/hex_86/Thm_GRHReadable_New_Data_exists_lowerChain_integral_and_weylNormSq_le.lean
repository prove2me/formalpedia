-- Prove2me | Theorems.hex_43.hex_86.Thm_GRHReadable_New_Data_exists_lowerChain_integral_and_weylNormSq_le
-- name    : GRHReadable.New.Data.exists_lowerChain_integral_and_weylNormSq_le
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T01:10:15.098394+00:00
-- url     : https://prove2.me/theorems/43863d75-7e69-53d5-a3d8-b3fa950cd277
-- title:
--   GRHReadable.New.Data.exists_lowerChain_integral_and_weylNormSq_le: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Finset.GRHReadable.Function.GRHReadable.Matrix.GRHReadable.New.LevelPlaces.LevelForm.GRHReadable.New.Rows.GRHReadable.New.Space.GRHReadable.New.Data`, with `open GRHReadable`, `open _root_.Real _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.Submodule _root_.GRHReadable.New.LevelPlaces.LevelForm _root_.GRHReadable.New.Space _root_.GRHReadable.New.Rows _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Function _root_.Function`):
--
--   ```lean
--   lemma exists_lowerChain_integral_and_weylNormSq_le : ∃ c : D.MFoldTwist → ℂˣ,
--       D.HasAbsUpToNormPower (fun ϑ : D.MFoldTwist ↦ c ϑ)
--         (∏ i ∈ range D.m, ∏ j ∈ range D.m, D.turnRatio i j) ∧
--       ∃ (r : D.gridLevelForms D.m →ₗ[ℂ] D.principalForms (D.spaceY 0)) (s : ℂ),
--         r.range = ⊤ ∧ s ≠ 0 ∧
--         (∀ (ϑ : D.MFoldTwist) (p : ℕ) [Fact p.Prime] (place : PadicPlace p)
--             (φ : D.gridLevelForms D.m),
--           p.Coprime ϑ.normQ → GaugeLe 1 1 (D.lastPathToAlgForm true φ.val) →
--           (c ϑ / c 1 : ℂ) • D.lowerChainAtLevel ϑ (s • r φ) ∈ integralForms (l := p) place) ∧
--         ∀ (σ : ℂ ≃+* ℂ) (φ : D.gridLevelForms D.m) (B : ℝ),
--           (∀ g : Gf D.E (D.LastPathIndex true 0),
--             weylNormSq (σ ∘ (D.lastPathToAlgForm true φ.val).val g) ≤ B) →
--           ∀ g : Gf D.E (D.Y D.m),
--             weylNormSq (σ ∘ (D.lowerChain .one (s • r φ)).val g) ≤
--               exp (2 * D.x ^ 201 * D.b ^ 2) * B
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.Gf` (definitions bundle `GRHReadableT000` of this split); `GRHReadable.New.WeylIndexFamily` and `GRHReadable.New.instDecidableEqInfinitePlace_solutions` (definitions bundle `GRHReadableT001` of this split); `GRHReadable.New.PadicPlace` (definitions bundle `GRHReadableT002` of this split); `GRHReadable.New.CMType` and `GRHReadable.New.Space` (definitions bundle `GRHReadableT005` of this split); `GRHReadable.New.WeylIndex` (definitions bundle `GRHReadableT008` of this split); `GRHReadable.New.Parameters` (definitions bundle `GRHReadableT010` of this split); `GRHReadable.New.Parameters.instCMTypeE` (definitions bundle `GRHReadableT027` of this split); `GRHReadable.New.typeKernel` (definitions bundle `GRHReadableT048` of this split); `GRHReadable.New.weylNormSq` (definitions bundle `GRHReadableT061` of this split); `GRHReadable.New.AlgForm` (definitions bundle `GRHReadableT076` of this split); `GRHReadable.New.Space.Form` (definitions bundle `GRHReadableT077` of this split); `GRHReadable.New.LevelPlaces.LevelForm` and `GRHReadable.New.LevelPlaces` (definitions bundle `GRHReadableT107` of this split); `GRHReadable.New.embValRing` (definitions bundle `GRHReadableT108` of this split); `GRHReadable.New.GaugeLe` (definitions bundle `GRHReadableT109` of this split); `GRHReadable.New.Data`, `GRHReadable.New.instFintypeBlockIndex`, `GRHReadable.New.Data.E`, `GRHReadable.New.Data.RowIndex`, `GRHReadable.New.Data.lastEntry` and `GRHReadable.New.Data.t` (definitions bundle `GRHReadableT126` of this split); `GRHReadable.New.decEqBlockIndex`, `GRHReadable.New.Data.GridIndex`, `GRHReadable.New.Data.Y`, `GRHReadable.New.Data.b`, `GRHReadable.New.Data.levelPlaces`, `GRHReadable.New.Data.paramW`, `GRHReadable.New.Data.principalForms`, `GRHReadable.New.Data.x`, `GRHReadable.New.Data.TameChar.normQ`, `GRHReadable.New.Data.TameChar.one` and `GRHReadable.New.Data.Twist` (definitions bundle `GRHReadableT144` of this split); `GRHReadable.New.LevelPlaces.LevelForm.integralForms` (definitions bundle `GRHReadableT145` of this split); `GRHReadable.New.Data.GridForm`, `GRHReadable.New.Data.LastPathForm`, `GRHReadable.New.Data.LastPathIndex`, `GRHReadable.New.Data.MFoldTwist`, `GRHReadable.New.Data.gridKernel`, `GRHReadable.New.Data.gridSigns`, `GRHReadable.New.Data.gridSpace`, `GRHReadable.New.Data.instOneMFoldTwist`, `GRHReadable.New.Data.lastPathColumns`, `GRHReadable.New.Data.lastPathDetExp`, `GRHReadable.New.Data.lastPathToAlgForm`, `GRHReadable.New.Data.signsY` and `GRHReadable.New.Data.spaceY` (definitions bundle `GRHReadableT158` of this split); `GRHReadable.New.Data.columnsY`, `GRHReadable.New.Data.lastLevelChar` and `GRHReadable.New.Data.lastResidueLevel` (definitions bundle `GRHReadableT159` of this split); `GRHReadable.New.Data.HasAbsUpToNormPower`, `GRHReadable.New.Data.lowerChain` and `GRHReadable.New.Data.lowerChainAtLevel` (definitions bundle `GRHReadableT168` of this split); `GRHReadable.New.Data.gridLevelForms` (definitions bundle `GRHReadableT170` of this split); `GRHReadable.New.Data.turnRatio` (definitions bundle `GRHReadableT175` of this split).
--
--   **Used by.** The proof of `GRHReadable.New.Data.exists_span_isAuxiliaryForm_eq_top` of this split imports it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_8a.hex_99.Def_GRHReadableT168
import Definitions.hex_91.hex_dd.Def_GRHReadableT170
import Definitions.hex_b8.hex_29.Def_GRHReadableT175

section

attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.LevelPlaces.LevelForm end GRHReadable.New.LevelPlaces.LevelForm
namespace GRHReadable.New.Rows end GRHReadable.New.Rows
namespace GRHReadable.New.Space end GRHReadable.New.Space
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

noncomputable section

namespace New.Data

open _root_.Real _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.Submodule _root_.GRHReadable.New.LevelPlaces.LevelForm _root_.GRHReadable.New.Space _root_.GRHReadable.New.Rows _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Function _root_.Function

variable {P : Parameters} (D : Data P)

lemma exists_lowerChain_integral_and_weylNormSq_le : ∃ c : D.MFoldTwist → ℂˣ,
    D.HasAbsUpToNormPower (fun ϑ : D.MFoldTwist ↦ c ϑ)
      (∏ i ∈ range D.m, ∏ j ∈ range D.m, D.turnRatio i j) ∧
    ∃ (r : D.gridLevelForms D.m →ₗ[ℂ] D.principalForms (D.spaceY 0)) (s : ℂ),
      r.range = ⊤ ∧ s ≠ 0 ∧
      (∀ (ϑ : D.MFoldTwist) (p : ℕ) [Fact p.Prime] (place : PadicPlace p)
          (φ : D.gridLevelForms D.m),
        p.Coprime ϑ.normQ → GaugeLe 1 1 (D.lastPathToAlgForm true φ.val) →
        (c ϑ / c 1 : ℂ) • D.lowerChainAtLevel ϑ (s • r φ) ∈ integralForms (l := p) place) ∧
      ∀ (σ : ℂ ≃+* ℂ) (φ : D.gridLevelForms D.m) (B : ℝ),
        (∀ g : Gf D.E (D.LastPathIndex true 0),
          weylNormSq (σ ∘ (D.lastPathToAlgForm true φ.val).val g) ≤ B) →
        ∀ g : Gf D.E (D.Y D.m),
          weylNormSq (σ ∘ (D.lowerChain .one (s • r φ)).val g) ≤
            exp (2 * D.x ^ 201 * D.b ^ 2) * B := by
  sorry

end New.Data

end
end GRHReadable
end
