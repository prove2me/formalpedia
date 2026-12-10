-- Prove2me | Theorems.hex_02.hex_f0.Thm_GRHReadable_New_Rows_twistFactor_smul_adjoint_glue_comp
-- name    : GRHReadable.New.Rows.twistFactor_smul_adjoint_glue_comp
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T01:20:33.826931+00:00
-- url     : https://prove2.me/theorems/02f0f2a4-9b57-575f-a73a-6ea45dbee3a5
-- title:
--   GRHReadable.New.Rows.twistFactor_smul_adjoint_glue_comp: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Finset.GRHReadable.MeasureTheory.GRHReadable.New.Data.GRHReadable.New.DescentPair.GRHReadable.New.LevelPlaces.GRHReadable.New.WeilData.GRHReadable.New.Rows`, with `open GRHReadable`, `open _root_.GRHReadable.Finset _root_.Finset _root_.Real _root_.ComplexConjugate _root_.GRHReadable.New.Data _root_.GRHReadable.New.WeilData _root_.Submodule _root_.Function.Embedding _root_.GRHReadable.MeasureTheory _root_.MeasureTheory`, `open _root_.LinearMap _root_.Fintype _root_.GRHReadable.New.LevelPlaces _root_.GRHReadable.New.DescentPair`):
--
--   ```lean
--   theorem twistFactor_smul_adjoint_glue_comp :
--       twistFactor j ϑ • (glue j ϑ).adjoint ∘ₗ D.goodLift ϑ j = periodLift j
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.instDecidableEqInfinitePlace_solutions`, `GRHReadable.New.Shape.MiddleIndex` and `GRHReadable.New.Shape` (definitions bundle `GRHReadableT001` of this split); `GRHReadable.New.stdSpace`, `GRHReadable.New.CMType` and `GRHReadable.New.Space` (definitions bundle `GRHReadableT005` of this split); `GRHReadable.New.Parameters` (definitions bundle `GRHReadableT010` of this split); `GRHReadable.New.Parameters.instCMTypeE` (definitions bundle `GRHReadableT027` of this split); `GRHReadable.New.instIsLevelPrincipalLevelOfFactNeRingOfIntegersOfNat` and `GRHReadable.New.principalLevel` (definitions bundle `GRHReadableT036` of this split); `GRHReadable.New.typeKernel` (definitions bundle `GRHReadableT048` of this split); `GRHReadable.New.Space.hasFiniteType_of_isLevel` (definitions bundle `GRHReadableT063` of this split); `GRHReadable.New.Modulus.ResidueRing` (definitions bundle `GRHReadableT076` of this split); `GRHReadable.New.Space.Form` (definitions bundle `GRHReadableT077` of this split); `GRHReadable.New.Modulus.instFintypeResidueRing` (definitions bundle `GRHReadableT093` of this split); `GRHReadable.New.StdClasses` (definitions bundle `GRHReadableT108` of this split); `GRHReadable.New.Data`, `GRHReadable.New.Data.E`, `GRHReadable.New.Data.InitIndex`, `GRHReadable.New.Data.RowIndex`, `GRHReadable.New.Data.n`, `GRHReadable.New.Data.piM`, `GRHReadable.New.Data.shape`, `GRHReadable.New.Data.t` and `GRHReadable.New.Data.Φ` (definitions bundle `GRHReadableT126` of this split); `GRHReadable.New.descentResidueLevel`, `GRHReadable.New.instFintypeStdClasses`, `GRHReadable.New.DescentPair.FormV`, `GRHReadable.New.DescentPair.columnCount`, `GRHReadable.New.DescentPair.detExp`, `GRHReadable.New.DescentPair`, `GRHReadable.New.DescentPair.residueLevelChar` and `GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm` (definitions bundle `GRHReadableT127` of this split); `GRHReadable.New.Data.CarrierIndex`, `GRHReadable.New.Data.ChoiceIndex`, `GRHReadable.New.Data.FirstFactorIndex`, `GRHReadable.New.Data.FlatIndex`, `GRHReadable.New.Data.LiftIndex`, `GRHReadable.New.Data.PadIndex`, `GRHReadable.New.Data.RowChoice`, `GRHReadable.New.Data.Twist`, `GRHReadable.New.Data.descentPair`, `GRHReadable.New.Data.goodForms`, `GRHReadable.New.Data.paramW`, `GRHReadable.New.Data.principalForms`, `GRHReadable.New.Data.reducedHalfGap`, `GRHReadable.New.Data.signsW`, `GRHReadable.New.Data.spaceW` and `GRHReadable.New.Data.untwistedModulus` (definitions bundle `GRHReadableT144` of this split); `GRHReadable.New.LevelPlaces.instInnerProductSpaceComplexLevelForm` (definitions bundle `GRHReadableT145` of this split); `GRHReadable.New.Data.SecondFactorClasses`, `GRHReadable.New.Data.SecondFactorIndex`, `GRHReadable.New.Data.goodLift` and `GRHReadable.New.Rows.SecondFactorFormValues` (definitions bundle `GRHReadableT158` of this split); `GRHReadable.New.Data.fact_piM_pow_ne_zero` (definitions bundle `GRHReadableT159` of this split); `GRHReadable.New.LevelPlaces.instFiniteDimensionalComplexLevelForm` (definitions bundle `GRHReadableT162` of this split); `GRHReadable.New.Data.FormTuples` (definitions bundle `GRHReadableT168` of this split); `GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues` and `GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues` (definitions bundle `GRHReadableT169` of this split); `GRHReadable.New.Rows.glue` (definitions bundle `GRHReadableT177` of this split); `GRHReadable.New.Rows.instFiniteComplexSecondFactorFormValues` (definitions bundle `GRHReadableT179` of this split); `GRHReadable.New.Rows.periodLift` and `GRHReadable.New.Rows.twistFactor` (definitions bundle `GRHReadableT190` of this split).
--
--   **Used by.** The proofs of `GRHReadable.New.Data.inner_goodLift_comparisonOp`, `GRHReadable.New.Data.isOrthogonalToFalseLifts_comparisonOp` and `GRHReadable.New.Rows.twistFactor_ne_zero` of this split import it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_50.hex_1a.Def_GRHReadableT190

section

attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Patching.BaseLevel.instFiniteDimensionalComplexSubtypeForallGfForallWeylIndexInfinitePlaceFstForallForallNatForallIntMemSubmoduleFormsFormsOfLevel _root_.GRHReadable.New.Patching.BaseLevel.instFintypeElemIsotypicEigensystem _root_.GRHReadable.New.Seesaw.instFintypeAwayLatticeQuotient _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instFiniteComplexSubtypeVGeneralLinearGroupFinCardLocFieldLocalFormRepMemSubmoduleLevelSpaceρProIwahoriOfNatMonoidHomSubgroupSubmoduleOfCyclicSpan _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.isProper_pi
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Data end GRHReadable.New.Data
namespace GRHReadable.New.DescentPair end GRHReadable.New.DescentPair
namespace GRHReadable.New.LevelPlaces end GRHReadable.New.LevelPlaces
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

noncomputable section

namespace New.Rows

open _root_.GRHReadable.Finset _root_.Finset _root_.Real _root_.ComplexConjugate _root_.GRHReadable.New.Data _root_.GRHReadable.New.WeilData _root_.Submodule _root_.Function.Embedding _root_.GRHReadable.MeasureTheory _root_.MeasureTheory

open _root_.LinearMap _root_.Fintype _root_.GRHReadable.New.LevelPlaces _root_.GRHReadable.New.DescentPair

variable {P : Parameters} {D : Data P} (j : D.LiftIndex)

variable (ϑ : D.Twist)

theorem twistFactor_smul_adjoint_glue_comp :
    twistFactor j ϑ • (glue j ϑ).adjoint ∘ₗ D.goodLift ϑ j = periodLift j := by
  sorry

end New.Rows

end
end GRHReadable
end
