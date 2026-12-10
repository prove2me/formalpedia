-- Prove2me | Theorems.hex_1d.hex_62.Thm_GRHReadable_New_Exchange_exists_forall_eq_zero_of_petersson_restrict_eq_zero
-- name    : GRHReadable.New.Exchange.exists_forall_eq_zero_of_petersson_restrict_eq_zero
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T01:06:26.907088+00:00
-- url     : https://prove2.me/theorems/1d623467-3118-5f33-9777-22358b799fc4
-- title:
--   GRHReadable.New.Exchange.exists_forall_eq_zero_of_petersson_restrict_eq_zero: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Finset.GRHReadable.Matrix.GRHReadable.MeasureTheory.GRHReadable.New.GRHReadable.New.DiscreteSeries.GRHReadable.New.Space.GRHReadable.New.U.GRHReadable`, with `open GRHReadable`, `open _root_.GRHReadable.New _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.Matrix.Norms.L2Operator _root_.ComplexConjugate _root_.GRHReadable.New.Space _root_.GRHReadable.New.DiscreteSeries _root_.GRHReadable.New.U`):
--
--   ```lean
--   lemma New.Exchange.exists_forall_eq_zero_of_petersson_restrict_eq_zero {t : n ⊕ Unit → ℤˣ}
--       {l : NumberField.InfinitePlace D.E → HCParam s}
--       {l' : NumberField.InfinitePlace D.E → HCParam t} {h_signs : s ⊕ᵥ 1 = t}
--       (h_gap : ∀ w : NumberField.InfinitePlace D.E, (l w).HasLargeGap (4 * A))
--       (h_gap' : ∀ w : NumberField.InfinitePlace D.E, (l' w).HasLargeGap (2 * A))
--       (h_entry : ∀ (w : NumberField.InfinitePlace D.E) (i : n), |l w i| ≤ L)
--       (h_rank : 8 * (card n + 1) ^ 2 < A) (h_exponent : N < A)
--       (h_dim : 2 * D.f * (card n + 1) + 2 ≤ A)
--       (h_cusp : D.M * cuspConst D.E n D.cyclotomicConductor ^ 2 ≤ β)
--       (h_rank_pow : 2000 * (card n + L + 1) ^ 6 ≤ β) (h_places : D.f ≤ β)
--       (h_pow_le : β ^ (20 * A * (D.f + 1)) ≤ m)
--       (h_level : ∀ w : NumberField.InfinitePlace D.E,
--         m ^ (3 * card n + 2) ≤ ‖Φ w D.gridLevelGen.val‖)
--       (h_place : ∀ w : NumberField.InfinitePlace D.E, ∃ ω : USign (s ⊕ᵥ (1 : Unit → ℤˣ)),
--         ‖(ω : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖ ^ 2 ≤ β ∧
--         volume.real {r : USign s | ‖(r : Matrix n n ℂ) - 1‖ ≤ 1} ≤ β ^ N *
--           ‖∫ r : USign s, (l w).dsCoeff r *
--             conj ((toHCParam (s ⊕ᵥ 1) (l' w)).dsCoeff
--               (ω⁻¹ * inl s 1 r * ω : USign (s ⊕ᵥ (1 : Unit → ℤˣ))))‖) :
--       ∃ g : GInf D.E t, ∀ y ∈ levelSpace (V.formRep (typeKernel l s)) D.chosenLevel,
--         (∀ φ ∈ levelSpace
--             (((V.sum (signedSpace D.E 1)).reindex (.refl (n ⊕ Unit)) h_signs).formRep
--               (typeKernel l' t))
--             (principalLevel (n ⊕ Unit) D.gridLevelGen),
--           V.petersson y
--             (fun x : G D.E s ↦ φ (G.reindex (.refl (n ⊕ Unit)) h_signs (.sum (x, 1)) * (g, 1))) = 0) →
--         y.val = 0
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.G`, `GRHReadable.New.GInf`, `GRHReadable.New.Gf`, `GRHReadable.New.U`, `GRHReadable.New.USign`, `GRHReadable.New.levelSpace`, `GRHReadable.New.signMatrix` and `GRHReadable.New.PlaceEmbedding` (definitions bundle `GRHReadableT000` of this split); `GRHReadable.New.Space` and `GRHReadable.New.CMType` (definitions bundle `GRHReadableT005` of this split); `GRHReadable.New.HCParam` and `GRHReadable.New.measureSpaceU` (definitions bundle `GRHReadableT006` of this split); `GRHReadable.New.Parameters` (definitions bundle `GRHReadableT010` of this split); `GRHReadable.New.instIsHermitianInvolutionSignMatrix`, `GRHReadable.New.G.reindex` and `GRHReadable.New.G.sum` (definitions bundle `GRHReadableT013` of this split); `GRHReadable.New.HCParam.dsCoeff` (definitions bundle `GRHReadableT014` of this split); `GRHReadable.New.HCParam.HasLargeGap` (definitions bundle `GRHReadableT015` of this split); `GRHReadable.New.toHCParam` (definitions bundle `GRHReadableT019` of this split); `GRHReadable.New.signedSpace`, `GRHReadable.New.Space.reindex` and `GRHReadable.New.Space.sum` (definitions bundle `GRHReadableT022` of this split); `GRHReadable.New.Parameters.instCMTypeE` and `GRHReadable.New.Parameters.instHasPrimitiveRoot5040E` (definitions bundle `GRHReadableT027` of this split); `GRHReadable.New.principalLevel` (definitions bundle `GRHReadableT036` of this split); `GRHReadable.New.typeKernel` (definitions bundle `GRHReadableT048` of this split); `GRHReadable.New.Space.petersson` (definitions bundle `GRHReadableT062` of this split); `GRHReadable.New.Space.Form`, `GRHReadable.New.Space.formRep` and `GRHReadable.New.Space.formSubmodule` (definitions bundle `GRHReadableT077` of this split); `GRHReadable.New.U.inl` (definitions bundle `GRHReadableT092` of this split); `GRHReadable.New.Data`, `GRHReadable.New.Data.E` and `GRHReadable.New.Data.M` (definitions bundle `GRHReadableT126` of this split); `GRHReadable.New.cuspConst` (definitions bundle `GRHReadableT128` of this split); `GRHReadable.New.Data.chosenLevel` and `GRHReadable.New.Data.f` (definitions bundle `GRHReadableT144` of this split); `GRHReadable.New.Data.cyclotomicConductor` (definitions bundle `GRHReadableT145` of this split); `GRHReadable.New.Data.gridLevelGen` (definitions bundle `GRHReadableT160` of this split).
--
--   **Used by.** The proof of `GRHReadable.New.Data.exists_forall_diagonalPeriodForm_ne_zero` of this split imports it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_2a.hex_51.Def_GRHReadableT160

section

attribute [-instance] _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.DiscreteSeries end GRHReadable.New.DiscreteSeries
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.U end GRHReadable.New.U
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

section DeepLevelTest

open _root_.GRHReadable.New _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.Matrix.Norms.L2Operator _root_.ComplexConjugate _root_.GRHReadable.New.Space _root_.GRHReadable.New.DiscreteSeries _root_.GRHReadable.New.U

variable {P : Parameters} {D : Data P} (n : Type) [Fintype n] [DecidableEq n] [Nonempty n]
  {s : n → ℤˣ} {V : Space D.E n s} (A : ℕ) {L N : ℕ}

variable {n A} {β m : ℝ}

variable (n A β) in
lemma New.Exchange.exists_forall_eq_zero_of_petersson_restrict_eq_zero {t : n ⊕ Unit → ℤˣ}
    {l : NumberField.InfinitePlace D.E → HCParam s}
    {l' : NumberField.InfinitePlace D.E → HCParam t} {h_signs : s ⊕ᵥ 1 = t}
    (h_gap : ∀ w : NumberField.InfinitePlace D.E, (l w).HasLargeGap (4 * A))
    (h_gap' : ∀ w : NumberField.InfinitePlace D.E, (l' w).HasLargeGap (2 * A))
    (h_entry : ∀ (w : NumberField.InfinitePlace D.E) (i : n), |l w i| ≤ L)
    (h_rank : 8 * (card n + 1) ^ 2 < A) (h_exponent : N < A)
    (h_dim : 2 * D.f * (card n + 1) + 2 ≤ A)
    (h_cusp : D.M * cuspConst D.E n D.cyclotomicConductor ^ 2 ≤ β)
    (h_rank_pow : 2000 * (card n + L + 1) ^ 6 ≤ β) (h_places : D.f ≤ β)
    (h_pow_le : β ^ (20 * A * (D.f + 1)) ≤ m)
    (h_level : ∀ w : NumberField.InfinitePlace D.E,
      m ^ (3 * card n + 2) ≤ ‖Φ w D.gridLevelGen.val‖)
    (h_place : ∀ w : NumberField.InfinitePlace D.E, ∃ ω : USign (s ⊕ᵥ (1 : Unit → ℤˣ)),
      ‖(ω : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖ ^ 2 ≤ β ∧
      volume.real {r : USign s | ‖(r : Matrix n n ℂ) - 1‖ ≤ 1} ≤ β ^ N *
        ‖∫ r : USign s, (l w).dsCoeff r *
          conj ((toHCParam (s ⊕ᵥ 1) (l' w)).dsCoeff
            (ω⁻¹ * inl s 1 r * ω : USign (s ⊕ᵥ (1 : Unit → ℤˣ))))‖) :
    ∃ g : GInf D.E t, ∀ y ∈ levelSpace (V.formRep (typeKernel l s)) D.chosenLevel,
      (∀ φ ∈ levelSpace
          (((V.sum (signedSpace D.E 1)).reindex (.refl (n ⊕ Unit)) h_signs).formRep
            (typeKernel l' t))
          (principalLevel (n ⊕ Unit) D.gridLevelGen),
        V.petersson y
          (fun x : G D.E s ↦ φ (G.reindex (.refl (n ⊕ Unit)) h_signs (.sum (x, 1)) * (g, 1))) = 0) →
      y.val = 0 := by
  sorry

end DeepLevelTest

end GRHReadable
end
