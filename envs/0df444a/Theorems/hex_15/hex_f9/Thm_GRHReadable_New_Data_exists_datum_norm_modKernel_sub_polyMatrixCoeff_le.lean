-- Prove2me | Theorems.hex_15.hex_f9.Thm_GRHReadable_New_Data_exists_datum_norm_modKernel_sub_polyMatrixCoeff_le
-- name    : GRHReadable.New.Data.exists_datum_norm_modKernel_sub_polyMatrixCoeff_le
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T01:03:42.157679+00:00
-- url     : https://prove2.me/theorems/15f91026-b394-5170-b9b2-ff3b95bef4ab
-- title:
--   GRHReadable.New.Data.exists_datum_norm_modKernel_sub_polyMatrixCoeff_le: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Finset.GRHReadable.Matrix.GRHReadable.New.Fock.GRHReadable.New.Rows.GRHReadable.New.WeilData.GRHReadable.New.Data`, with `open GRHReadable`, `open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.MvPolynomial _root_.GRHReadable.Finset _root_.Finset _root_.Matrix.Norms.L2Operator _root_.GRHReadable.New.Rows _root_.GRHReadable.New.Fock _root_.GRHReadable.New.WeilData _root_.Fintype _root_.Prod _root_.Sum`):
--
--   ```lean
--   theorem exists_datum_norm_modKernel_sub_polyMatrixCoeff_le {n n' : Type} [Fintype n] [DecidableEq n]
--       [Fintype n'] [DecidableEq n'] [Nonempty n] [Nonempty n'] {s : n → ℤˣ} {s' : n' → ℤˣ}
--       (V : Space D.E n s) (V' : Space D.E n' s') (h_rank : card n ≤ D.t) (h_rank' : card n' ≤ D.t)
--       {χ χ' : AutChar D.E} {γ e : D.Φ → ℤ} {ψ ψ' : (w : FinPlace D.E) → MulChar (ResField w) ℂ}
--       (hχ : χ.HasWeight γ ψ) (hχ' : χ'.HasWeight e ψ') {Q : MvPolynomial (D.Φ × n' × n) ℂ} {d : ℕ}
--       (hQ : ∀ (r : ℝ) (y : D.Φ × n' × n → ℂ), Q.eval (r • y) = r ^ d * Q.eval y)
--       (hd : d ≤ D.b * √D.b) {g : New.G D.E s} {g' : New.G D.E s'}
--       (h_min : (D.b ^ 13)⁻¹ ≤ (V.move g).firstMinimum * (V'.move g').firstMinimum) :
--       ∃ Ψ : Matrix n' n (D.untwistedModulus 2).ResidueRing → ℂ, ∀ (h : GInf D.E s) (h' : GInf D.E s'),
--         ‖modKernel V V' χ χ' (D.untwistedModulus 2) Ψ Q (g * (h, 1)) (g' * (h', 1)) -
--             polyMatrixCoeff s s' γ e Q h h'‖ ≤
--           (D.b ^ (20 * nStar D))⁻¹ * (maxOpNorm h * maxOpNorm h') ^ (6 * nStar D) *
--             ‖polyMatrixCoeff s s' γ e Q 1 1‖
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.FinPlace`, `GRHReadable.New.G`, `GRHReadable.New.GInf`, `GRHReadable.New.Gf`, `GRHReadable.New.ResField` and `GRHReadable.New.USign` (definitions bundle `GRHReadableT000` of this split); `GRHReadable.New.AutChar`, `GRHReadable.New.Space` and `GRHReadable.New.CMType` (definitions bundle `GRHReadableT005` of this split); `GRHReadable.New.Parameters` (definitions bundle `GRHReadableT010` of this split); `GRHReadable.New.AutChar.HasWeight` (definitions bundle `GRHReadableT016` of this split); `GRHReadable.New.Space.move` (definitions bundle `GRHReadableT022` of this split); `GRHReadable.New.Parameters.instCMTypeE` (definitions bundle `GRHReadableT027` of this split); `GRHReadable.New.Space.firstMinimum` (definitions bundle `GRHReadableT032` of this split); `GRHReadable.New.Modulus.ResidueRing` (definitions bundle `GRHReadableT076` of this split); `GRHReadable.New.Parameters.instWeilDataE` (definitions bundle `GRHReadableT078` of this split); `GRHReadable.New.modKernel` (definitions bundle `GRHReadableT107` of this split); `GRHReadable.New.Data`, `GRHReadable.New.Data.E`, `GRHReadable.New.Data.t` and `GRHReadable.New.Data.Φ` (definitions bundle `GRHReadableT126` of this split); `GRHReadable.New.Rows.maxOpNorm` (definitions bundle `GRHReadableT128` of this split); `GRHReadable.New.Rows.polyMatrixCoeff` (definitions bundle `GRHReadableT143` of this split); `GRHReadable.New.Data.b` and `GRHReadable.New.Data.untwistedModulus` (definitions bundle `GRHReadableT144` of this split); `GRHReadable.New.Data.nStar` (definitions bundle `GRHReadableT166` of this split).
--
--   **Used by.** The proof of `GRHReadable.New.Data.exists_choiceFn_approx` of this split imports it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_cd.hex_a7.Def_GRHReadableT166

section

attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instTraceOne𝔸f
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.Rows end GRHReadable.New.Rows
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

namespace New.Data

section NaturalFormNear

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.MvPolynomial _root_.GRHReadable.Finset _root_.Finset _root_.Matrix.Norms.L2Operator _root_.GRHReadable.New.Rows _root_.GRHReadable.New.Fock _root_.GRHReadable.New.WeilData _root_.Fintype _root_.Prod _root_.Sum

variable {P : Parameters} {D : Data P} (j : D.LiftIndex)

theorem exists_datum_norm_modKernel_sub_polyMatrixCoeff_le {n n' : Type} [Fintype n] [DecidableEq n]
    [Fintype n'] [DecidableEq n'] [Nonempty n] [Nonempty n'] {s : n → ℤˣ} {s' : n' → ℤˣ}
    (V : Space D.E n s) (V' : Space D.E n' s') (h_rank : card n ≤ D.t) (h_rank' : card n' ≤ D.t)
    {χ χ' : AutChar D.E} {γ e : D.Φ → ℤ} {ψ ψ' : (w : FinPlace D.E) → MulChar (ResField w) ℂ}
    (hχ : χ.HasWeight γ ψ) (hχ' : χ'.HasWeight e ψ') {Q : MvPolynomial (D.Φ × n' × n) ℂ} {d : ℕ}
    (hQ : ∀ (r : ℝ) (y : D.Φ × n' × n → ℂ), Q.eval (r • y) = r ^ d * Q.eval y)
    (hd : d ≤ D.b * √D.b) {g : New.G D.E s} {g' : New.G D.E s'}
    (h_min : (D.b ^ 13)⁻¹ ≤ (V.move g).firstMinimum * (V'.move g').firstMinimum) :
    ∃ Ψ : Matrix n' n (D.untwistedModulus 2).ResidueRing → ℂ, ∀ (h : GInf D.E s) (h' : GInf D.E s'),
      ‖modKernel V V' χ χ' (D.untwistedModulus 2) Ψ Q (g * (h, 1)) (g' * (h', 1)) -
          polyMatrixCoeff s s' γ e Q h h'‖ ≤
        (D.b ^ (20 * nStar D))⁻¹ * (maxOpNorm h * maxOpNorm h') ^ (6 * nStar D) *
          ‖polyMatrixCoeff s s' γ e Q 1 1‖ := by
  sorry

end NaturalFormNear

end New.Data
end GRHReadable
end
