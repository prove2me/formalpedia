-- Prove2me | Theorems.hex_2c.hex_b2.Thm_GRHReadable_New_Data_leastValLE_six_of_isNearPair
-- name    : GRHReadable.New.Data.leastValLE_six_of_isNearPair
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T01:07:36.020679+00:00
-- url     : https://prove2.me/theorems/2cb2661d-2207-562a-8ba5-4d18190d984d
-- title:
--   GRHReadable.New.Data.leastValLE_six_of_isNearPair: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Finset.GRHReadable.Nat.GRHReadable.New.CMLattice.GRHReadable.New.Parameters.GRHReadable.New.Data`, with `open GRHReadable`, `open _root_.MvPowerSeries _root_.GRHReadable.Finset _root_.Finset _root_.MvPowerSeries.Finset _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat _root_.GRHReadable.New.Parameters _root_.GRHReadable.New.CMLattice`):
--
--   ```lean
--   lemma leastValLE_six_of_isNearPair (D : Data P) {p : ℕ} [Fact p.Prime] [PadicPlace p]
--       {J : Type} [Fintype J] {w : J → D.E} {c : J → ℕ} (hw : IsTightFrame w c D.M)
--       (h_nonsplit : chiK P.d p ≠ 1) (hp2 : 2 < p) (hk : p ≤ D.k) {Φ₀ : Finset D.Φ} {e : D.Φ → ℕ}
--       (he : ∀ τ ∈ Φ₀, D.IsNearPair p τ (e τ)) (j : D.Φ → ℕ) :
--       P.cmCurve.LeastValLE (p := p) (P.resolutionForms D.towerExp w) c 6
--         (powerDegree p Φ₀ e j + partnerDegree (P.partner D.towerExp p) Φ₀ e j)
--         (gammaPrime P.d p *
--             (powerDegree p Φ₀ e j + partnerDegree (P.partner D.towerExp p) Φ₀ e j).degree -
--           ∑ τ ∈ Φ₀, (j τ : ℝ) - ∑ x : D.Φ × Unit, (padicValNat p (powerDegree p Φ₀ e j x)! : ℝ) -
--           ∑ x : D.Φ × Unit,
--             (padicValNat p (partnerDegree (P.partner D.towerExp p) Φ₀ e j x)! : ℝ))
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.PadicPlace`, `GRHReadable.New.chiK` and `GRHReadable.New.PrimeSevenModEight` (definitions bundle `GRHReadableT002` of this split); `GRHReadable.New.Parameters` and `GRHReadable.New.Parameters.instPrimeSevenModEight` (definitions bundle `GRHReadableT010` of this split); `GRHReadable.New.Parameters.E` and `GRHReadable.New.Parameters.Φ` (definitions bundle `GRHReadableT018` of this split); `GRHReadable.New.Parameters.instCMTypeE` (definitions bundle `GRHReadableT027` of this split); `GRHReadable.New.IsTightFrame` (definitions bundle `GRHReadableT049` of this split); `GRHReadable.New.Parameters.instWeilDataE` (definitions bundle `GRHReadableT078` of this split); `GRHReadable.New.Parameters.cmCurve` (definitions bundle `GRHReadableT107` of this split); `GRHReadable.New.gammaPrime` (definitions bundle `GRHReadableT111` of this split); `GRHReadable.New.Data`, `GRHReadable.New.CMLattice.LeastValLE`, `GRHReadable.New.Data.E`, `GRHReadable.New.Data.M`, `GRHReadable.New.Data.k` and `GRHReadable.New.Data.Φ` (definitions bundle `GRHReadableT126` of this split); `GRHReadable.New.Parameters.partner` (definitions bundle `GRHReadableT147` of this split); `GRHReadable.New.partnerDegree` and `GRHReadable.New.powerDegree` (definitions bundle `GRHReadableT157` of this split); `GRHReadable.New.Data.IsNearPair` (definitions bundle `GRHReadableT161` of this split); `GRHReadable.New.Parameters.resolutionForms` (definitions bundle `GRHReadableT167` of this split).
--
--   **Used by.** The proof of `GRHReadable.New.Data.exists_rpow_neg_localPrimeSumTotal_le_norm_coeff` of this split imports it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_51.hex_f7.Def_GRHReadableT161
import Definitions.hex_df.hex_80.Def_GRHReadableT167

section

attribute [-instance] _root_.GRHReadable.New.Data.instHasLogBoundCastRealϱHAddHDivLogXOfNatIteEqBoolTrueNeg _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isProper_pi
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.CMLattice end GRHReadable.New.CMLattice
namespace GRHReadable.New.Parameters end GRHReadable.New.Parameters
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

section SharpnessCases

open _root_.MvPowerSeries _root_.GRHReadable.Finset _root_.Finset _root_.MvPowerSeries.Finset _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat _root_.GRHReadable.New.Parameters _root_.GRHReadable.New.CMLattice

namespace New.Data

variable {P : Parameters}

lemma leastValLE_six_of_isNearPair (D : Data P) {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {J : Type} [Fintype J] {w : J → D.E} {c : J → ℕ} (hw : IsTightFrame w c D.M)
    (h_nonsplit : chiK P.d p ≠ 1) (hp2 : 2 < p) (hk : p ≤ D.k) {Φ₀ : Finset D.Φ} {e : D.Φ → ℕ}
    (he : ∀ τ ∈ Φ₀, D.IsNearPair p τ (e τ)) (j : D.Φ → ℕ) :
    P.cmCurve.LeastValLE (p := p) (P.resolutionForms D.towerExp w) c 6
      (powerDegree p Φ₀ e j + partnerDegree (P.partner D.towerExp p) Φ₀ e j)
      (gammaPrime P.d p *
          (powerDegree p Φ₀ e j + partnerDegree (P.partner D.towerExp p) Φ₀ e j).degree -
        ∑ τ ∈ Φ₀, (j τ : ℝ) - ∑ x : D.Φ × Unit, (padicValNat p (powerDegree p Φ₀ e j x)! : ℝ) -
        ∑ x : D.Φ × Unit,
          (padicValNat p (partnerDegree (P.partner D.towerExp p) Φ₀ e j x)! : ℝ)) := by
  sorry

end New.Data

end SharpnessCases
end GRHReadable
end
