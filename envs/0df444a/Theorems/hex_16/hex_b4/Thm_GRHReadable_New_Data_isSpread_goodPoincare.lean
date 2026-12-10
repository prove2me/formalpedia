-- Prove2me | Theorems.hex_16.hex_b4.Thm_GRHReadable_New_Data_isSpread_goodPoincare
-- name    : GRHReadable.New.Data.isSpread_goodPoincare
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T01:19:58.214719+00:00
-- url     : https://prove2.me/theorems/16b463f6-bbff-5f1e-a1b6-480d8c157c23
-- title:
--   GRHReadable.New.Data.isSpread_goodPoincare: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.New.Filling.GRHReadable.New.Data`, with `open GRHReadable`, `open _root_.Module _root_.Submodule _root_.GRHReadable.New.Filling _root_.Fintype`):
--
--   ```lean
--   theorem isSpread_goodPoincare : IsSpread D.goodPoincare (3 / 2 * (8 * D.b ^ 2)⁻¹)
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.Gf`, `GRHReadable.New.U` and `GRHReadable.New.isIntegral_rat` (definitions bundle `GRHReadableT000` of this split); `GRHReadable.New.stdSpace`, `GRHReadable.New.CMType`, `GRHReadable.New.Space` and `GRHReadable.New.Space.embFin` (definitions bundle `GRHReadableT005` of this split); `GRHReadable.New.WeylIndex` (definitions bundle `GRHReadableT008` of this split); `GRHReadable.New.Parameters` (definitions bundle `GRHReadableT010` of this split); `GRHReadable.New.Parameters.instCMTypeE` (definitions bundle `GRHReadableT027` of this split); `GRHReadable.New.IsSpread` (definitions bundle `GRHReadableT043` of this split); `GRHReadable.New.typeKernel` (definitions bundle `GRHReadableT048` of this split); `GRHReadable.New.SmoothForm` and `GRHReadable.New.Space.weightRep` (definitions bundle `GRHReadableT076` of this split); `GRHReadable.New.Space.Form` (definitions bundle `GRHReadableT077` of this split); `GRHReadable.New.Data`, `GRHReadable.New.Data.E`, `GRHReadable.New.Data.InitIndex`, `GRHReadable.New.Data.RowIndex`, `GRHReadable.New.Data.X`, `GRHReadable.New.Data.columnCount`, `GRHReadable.New.Data.lastEntry` and `GRHReadable.New.Data.n` (definitions bundle `GRHReadableT126` of this split); `GRHReadable.New.Data.SourceForm`, `GRHReadable.New.Data.b`, `GRHReadable.New.Data.chosenGL`, `GRHReadable.New.Data.paramW` and `GRHReadable.New.Data.principalForms` (definitions bundle `GRHReadableT144` of this split); `GRHReadable.New.Data.signsY` and `GRHReadable.New.Data.spaceY` (definitions bundle `GRHReadableT158` of this split); `GRHReadable.New.Data.targetForms` (definitions bundle `GRHReadableT168` of this split); `GRHReadable.New.Data.goodPoincare` (definitions bundle `GRHReadableT190` of this split).
--
--   **Used by.** The proof of `GRHReadable.New.Data.enough_forms` of this split imports it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_50.hex_1a.Def_GRHReadableT190

section

attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.gridChar_hasWeight _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNeZeroNatM_1 _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Patching.BaseLevel.instFiniteDimensionalComplexSubtypeForallGfForallWeylIndexInfinitePlaceFstForallForallNatForallIntMemSubmoduleFormsFormsOfLevel _root_.GRHReadable.New.Patching.BaseLevel.instFintypeElemIsotypicEigensystem _root_.GRHReadable.New.Rows.instFiniteComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues _root_.GRHReadable.New.Seesaw.instFintypeAwayLatticeQuotient _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFiniteComplexSubtypeVGeneralLinearGroupFinCardLocFieldLocalFormRepMemSubmoduleLevelSpaceρProIwahoriOfNatMonoidHomSubgroupSubmoduleOfCyclicSpan _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi
namespace GRHReadable.New.Filling end GRHReadable.New.Filling
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

namespace New.Data

variable {P : Parameters} (D : Data P)

section Spreading

open _root_.Module _root_.Submodule _root_.GRHReadable.New.Filling _root_.Fintype

theorem isSpread_goodPoincare : IsSpread D.goodPoincare (3 / 2 * (8 * D.b ^ 2)⁻¹) := by
  sorry

end Spreading

end New.Data
end GRHReadable
end
