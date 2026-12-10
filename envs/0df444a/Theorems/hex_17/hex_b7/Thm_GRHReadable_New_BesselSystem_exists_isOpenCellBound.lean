-- Prove2me | Theorems.hex_17.hex_b7.Thm_GRHReadable_New_BesselSystem_exists_isOpenCellBound
-- name    : GRHReadable.New.BesselSystem.exists_isOpenCellBound
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T00:41:45.197626+00:00
-- url     : https://prove2.me/theorems/17b7c11a-4712-5155-9f61-eca304b8ae1c
-- title:
--   GRHReadable.New.BesselSystem.exists_isOpenCellBound: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Finset.GRHReadable.Matrix.GRHReadable.MeasureTheory.GRHReadable.New.RealPlace.GRHReadable.Subgroup.GRHReadable`, with `open GRHReadable`, `open _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.RealPlace _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Matrix.Norms.L2Operator _root_.ProbabilityTheory _root_.ENNReal _root_.Metric _root_.IdemSemiring _root_.Measure _root_.MeasureTheory.Measure _root_.ComplexConjugate _root_.Fin _root_.Matrix.Fin`):
--
--   ```lean
--   lemma New.BesselSystem.exists_isOpenCellBound {𝔰 : Shape} {B : ℝ} {f : ℕ} {ρ : ℝ} {γ y : 𝔰.G₁}
--       (X : BesselSystem 𝔰 B f) (hγ : 0 < gramDiscReal (realFrameGram γ))
--       (hy : y ∈ frameBox ρ) (hγy : γ⁻¹ * y ∈ frameBox ρ) (hρ : B ≤ ρ) :
--       ∃ (A : Set 𝔰.G₁) (ν : Measure 𝔰.G₁) (m : Measure 𝔰.FixerFactors) (t : 𝔰.FixerFactors → 𝔰.G₁),
--         X.IsOpenCellBound γ ρ A ν m t
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.U` and `GRHReadable.New.instMeasurableSpaceMatrix_solutions` (definitions bundle `GRHReadableT000` of this split); `GRHReadable.New.Shape`, `GRHReadable.New.Shape.BesselIndex`, `GRHReadable.New.Shape.MiddleIndex` and `GRHReadable.New.Shape.middleGram` (definitions bundle `GRHReadableT001` of this split); `GRHReadable.New.Shape.Form.G` and `GRHReadable.New.Shape.Form.besselU0` (definitions bundle `GRHReadableT005` of this split); `GRHReadable.New.BesselSystem`, `GRHReadable.New.realFrameGram` and `GRHReadable.New.Shape.G₁` (definitions bundle `GRHReadableT034` of this split); `GRHReadable.New.frameBox` and `GRHReadable.New.RealPlace.gramDiscReal` (definitions bundle `GRHReadableT048` of this split); `GRHReadable.New.BesselSystem.IsOpenCellBound` (definitions bundle `GRHReadableT092` of this split); `GRHReadable.New.Shape.FixerFactors` (definitions bundle `GRHReadableT125` of this split).
--
--   **Used by.** The proof of `GRHReadable.New.Filling.enorm_integral_besselKernel_le` of this split imports it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_1f.hex_b2.Def_GRHReadableT125

section

attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.RealPlace end GRHReadable.New.RealPlace
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

section OpenCellBound

open _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.RealPlace _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Matrix.Norms.L2Operator _root_.ProbabilityTheory _root_.ENNReal _root_.Metric _root_.IdemSemiring _root_.Measure _root_.MeasureTheory.Measure _root_.ComplexConjugate _root_.Fin _root_.Matrix.Fin

lemma New.BesselSystem.exists_isOpenCellBound {𝔰 : Shape} {B : ℝ} {f : ℕ} {ρ : ℝ} {γ y : 𝔰.G₁}
    (X : BesselSystem 𝔰 B f) (hγ : 0 < gramDiscReal (realFrameGram γ))
    (hy : y ∈ frameBox ρ) (hγy : γ⁻¹ * y ∈ frameBox ρ) (hρ : B ≤ ρ) :
    ∃ (A : Set 𝔰.G₁) (ν : Measure 𝔰.G₁) (m : Measure 𝔰.FixerFactors) (t : 𝔰.FixerFactors → 𝔰.G₁),
      X.IsOpenCellBound γ ρ A ν m t := by
  sorry

end OpenCellBound
end GRHReadable
end
