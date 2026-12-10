-- Prove2me | Theorems.hex_0b.hex_ac.Thm_GRHReadable_New_IsChar_mem_virtualChars
-- name    : GRHReadable.New.IsChar.mem_virtualChars
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T00:12:50.378884+00:00
-- url     : https://prove2.me/theorems/0bac8f1f-33f3-520b-9635-84b50d45c070
-- title:
--   GRHReadable.New.IsChar.mem_virtualChars: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.AddChar.GRHReadable.Finset.GRHReadable.Subgroup.GRHReadable.New`, with `open GRHReadable`, `open _root_.ComplexConjugate _root_.Submodule _root_.GRHReadable.AddChar _root_.AddChar _root_.LinearMap _root_.IsMulCommutative _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Subgroup _root_.Subgroup`):
--
--   ```lean
--   lemma IsChar.mem_virtualChars (hχ : IsChar χ) : χ ∈ virtualChars S G
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.IsChar` and `GRHReadable.New.virtualChars` (definitions bundle `GRHReadableT031` of this split).
--
--   **Used by.** The proofs of `GRHReadable.New.Data.exists_span_isAuxiliaryForm_eq_top`, `GRHReadable_New_Data_indexLe_normalizedPoincare`, `GRHReadable.New.Data.isSpread_goodPoincare`, `GRHReadable.New.Data.primeRemainder_le`, `GRHReadable.New.Data.span_short_integralRamified_eq_top`, `GRHReadable.New.DescentPair.normSqAt_starProjection_le`, `GRHReadable_New_Filling_HasAmplitudeBlocks_hilbertSchmidtNorm_asAlgebraHom_comp_sq_le`, `GRHReadable.New.Filling.HasAmplitudeBlocks.hilbertSchmidtNorm_one_sub_piTensorElem_comp_sq_le`, `GRHReadable.New.Filling.HasAmplitudeBlocks.hilbertSchmidtNorm_sum_smul_sub_besselTranslate_sq_le`, `GRHReadable.New.Filling.HasAmplitudeBlocks.isNearIsometry_piTensorElem_comp`, `GRHReadable.New.GaloisRep.Attached.isLabelledAt`, `GRHReadable.New.IsIrreducibleChar.extend_semidirect`, `GRHReadable.New.IsLabel.isIrreducibleChar_labelChar`, `GRHReadable.New.Lift.mul`, `GRHReadable.New.Rows.isOrthogonalToFalseLifts_glue_periodLift`, `GRHReadable.New.Selmer.IsFormOfType.isRepOfType_normalisedRep`, `GRHReadable.New.Selmer.denominatorLe_clearingBound`, `GRHReadable.New.Selmer.exists_isMainSummand_descentPair`, `GRHReadable.New.Selmer.normalisedRep_quadratic_on_inertia`, `GRHReadable.New.exists_baseChange_hasLabel`, `GRHReadable.New.exists_isChar_descendsTo_labelChar`, `GRHReadable.New.exists_lift_brauerLift`, `GRHReadable.New.lift_detChar` and `GRHReadable.New.shintani_lift_labelChar` of this split import it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_34.hex_37.Def_GRHReadableT031

section

attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.AddChar end GRHReadable.AddChar
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

noncomputable section

namespace New

section VirtualCharacters

open _root_.ComplexConjugate _root_.Submodule _root_.GRHReadable.AddChar _root_.AddChar _root_.LinearMap _root_.IsMulCommutative _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Subgroup _root_.Subgroup

attribute [local instance low] Fintype.ofFinite

variable {S : Type*} [CommSemiring S] [Algebra S ℂ]
  {G : Type*} [Group G] {χ ψ f : G → ℂ}

lemma IsChar.mem_virtualChars (hχ : IsChar χ) : χ ∈ virtualChars S G := by
  sorry

end VirtualCharacters

end New

end
end GRHReadable
end
