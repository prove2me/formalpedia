-- Prove2me | solution 1 for CountingMatroid.Analysis.OmittedTutteNormalization.normalized_tutte_coefficient
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-10-24T15:31:03.420371+00:00
-- url     : https://prove2.me/submissions/3cf7d60d-a2e0-4cc2-9c5d-38007220ff46

import Definitions.hex_23.hex_3c.Def_CountingMatroidSupport_Computation_Charged
import Definitions.hex_88.hex_78.Def_CountingMatroidSupport_Computation_Charged_Extension1
import Definitions.hex_43.hex_3e.Def_CountingMatroidSupport_Computation_Charged_Extension2
import Definitions.hex_30.hex_6e.Def_CountingMatroidSupport_Computation_Cost
import Definitions.hex_64.hex_e9.Def_CountingMatroidSupport_Computation_Cost_Extension1
import Definitions.hex_f2.hex_92.Def_CountingMatroidSupport_Computation_Dict
import Definitions.hex_5d.hex_5e.Def_CountingMatroidSupport_Computation_Heap
import Definitions.hex_b3.hex_8b.Def_CountingMatroidSupport_Computation_Machine
import Definitions.hex_c9.hex_4f.Def_CountingMatroidSupport_Computation_Machine_Extension1
import Definitions.hex_8a.hex_b6.Def_CountingMatroidSupport_Computation_Num
import Definitions.hex_5a.hex_35.Def_CountingMatroidSupport_Computation_Queue
import Definitions.hex_e3.hex_9d.Def_CountingMatroidSupport_Computation_Rand
import Definitions.hex_62.hex_f7.Def_CountingMatroidSupport_Computation_Roster
import Definitions.hex_66.hex_af.Def_CountingMatroidSupport_Computation_Slot
import Definitions.hex_63.hex_ed.Def_CountingMatroidSupport_Computation_Space
import Definitions.hex_92.hex_04.Def_CountingMatroidSupport_Computation_Std
import Definitions.hex_30.hex_e3.Def_CountingMatroid_Analysis_BoundedRunPhase
import Definitions.hex_47.hex_3d.Def_CountingMatroid_Analysis_BoundedRunPhaseHistory
import Definitions.hex_b6.hex_b6.Def_CountingMatroid_Analysis_ConditionalDefectCoefficients
import Definitions.hex_0e.hex_95.Def_CountingMatroid_Analysis_ConditionalDefectExtractionCoefficients
import Definitions.hex_d9.hex_f2.Def_CountingMatroid_Analysis_ConditionalDefectQuadratics
import Definitions.hex_b8.hex_d3.Def_CountingMatroid_Analysis_CubicTensorContraction
import Definitions.hex_d0.hex_d4.Def_CountingMatroid_Analysis_DefectPartitionQuadraticConstruction
import Definitions.hex_73.hex_0c.Def_CountingMatroid_Analysis_FirstPhaseFailure
import Definitions.hex_b3.hex_06.Def_CountingMatroid_Analysis_InitialMultipliersGood
import Definitions.hex_87.hex_3b.Def_CountingMatroid_Analysis_LorentzianDirectionalSignature
import Definitions.hex_71.hex_c2.Def_CountingMatroid_Analysis_OmittedRankWeightPolynomial
import Definitions.hex_dd.hex_c2.Def_CountingMatroid_Analysis_OmittedSlotQuadratic
import Definitions.hex_11.hex_8d.Def_CountingMatroid_Analysis_OmittedTutteNormalization
import Definitions.hex_99.hex_5e.Def_CountingMatroid_Analysis_QuadraticNonpositiveHyperplane
import Definitions.hex_69.hex_fb.Def_CountingMatroid_Analysis_RankWeightQuadraticSignature
import Definitions.hex_9a.hex_a9.Def_CountingMatroid_Analysis_RankWeightSupportExchange
import Definitions.hex_7f.hex_eb.Def_CountingMatroid_Analysis_ScheduleConfidence
import Definitions.hex_f5.hex_ec.Def_CountingMatroid_Analysis_SquarefreeCoordinateHessian
import Definitions.hex_c6.hex_3c.Def_CountingMatroid_Analysis_ThreePairSignatureSchur
import Definitions.hex_b3.hex_3d.Def_CountingMatroid_Analysis_TransversalPartition
import Definitions.hex_80.hex_b6.Def_CountingMatroid_Analysis_TransversalProjection
import Definitions.hex_b8.hex_6f.Def_CountingMatroid_Interface_Pseudocode
import Definitions.hex_a5.hex_3f.Def_CountingMatroid_Interface_Pseudocode_Extension1
import Definitions.hex_b7.hex_23.Def_CountingMatroid_Model_Operations
import Definitions.hex_13.hex_a0.Def_CountingMatroid_Model_Prelude
import Definitions.hex_f0.hex_59.Def_CountingMatroid_Model_Program
import Definitions.hex_a8.hex_2c.Def_CountingMatroid_Model_Run
import Definitions.hex_30.hex_a5.Def_CountingMatroid_Model_Subroutines
import Lean
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Combinatorics.Matroid.Sum
import Mathlib.Data.BitVec
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finsupp.Indicator
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Induction
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Count
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.Set.Finite.List
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.Instances.Real.Lemmas
import Theorems.hex_a7.hex_31.Thm_CountingMatroid_Analysis_ConditionalDefectExtractionCoefficients_restriction_coefficient
import Theorems.hex_a4.hex_30.Thm_CountingMatroid_Analysis_OmittedTutteNormalization_tutte_term_monomial

namespace CountingMatroid.Interface
end CountingMatroid.Interface
namespace CountingMatroid.Meta
end CountingMatroid.Meta
namespace Arlib
end Arlib
namespace CountingMatroid.Analysis.TransversalRankBridge
end CountingMatroid.Analysis.TransversalRankBridge
namespace CountingMatroid.Analysis.GreedyRankCorrect
end CountingMatroid.Analysis.GreedyRankCorrect
namespace CountingMatroid.Analysis.TwoLabelDerivativeNilpotence
end CountingMatroid.Analysis.TwoLabelDerivativeNilpotence
namespace CountingMatroid.Analysis.MixedDirectionalRankWeightSignature
end CountingMatroid.Analysis.MixedDirectionalRankWeightSignature
namespace CountingMatroid.Analysis.RankWeightCoordinateLorentzian
end CountingMatroid.Analysis.RankWeightCoordinateLorentzian
namespace CountingMatroid.Analysis.RankWeightCoordinateSignature
end CountingMatroid.Analysis.RankWeightCoordinateSignature
namespace CountingMatroid.Analysis.RankWeightResidualSignature
end CountingMatroid.Analysis.RankWeightResidualSignature
namespace CountingMatroid.Analysis.RankWeightClosurePair
end CountingMatroid.Analysis.RankWeightClosurePair
namespace CountingMatroid.Analysis.ClosureClassQuadraticBound
end CountingMatroid.Analysis.ClosureClassQuadraticBound
namespace CountingMatroid.Analysis.SquarefreeFullDerivative
end CountingMatroid.Analysis.SquarefreeFullDerivative
namespace CountingMatroid.Analysis.BinaryRankWeightSignature
end CountingMatroid.Analysis.BinaryRankWeightSignature
namespace CountingMatroid.Analysis.CubicDirectionalSignature
end CountingMatroid.Analysis.CubicDirectionalSignature
namespace CountingMatroid.Analysis.CubicTensorRayleighContraction
end CountingMatroid.Analysis.CubicTensorRayleighContraction
namespace CountingMatroid.Analysis.NonnegativeContractionLimit
end CountingMatroid.Analysis.NonnegativeContractionLimit
namespace CountingMatroid.Analysis.QuadraticHyperplanePointwiseLimit
end CountingMatroid.Analysis.QuadraticHyperplanePointwiseLimit
namespace CountingMatroid.Analysis.ConnectedRayleighHyperplane
end CountingMatroid.Analysis.ConnectedRayleighHyperplane
namespace CountingMatroid.Analysis.ConnectedNormalizedRayleigh
end CountingMatroid.Analysis.ConnectedNormalizedRayleigh
namespace CountingMatroid.Analysis.ConnectedLaplacianKernel
end CountingMatroid.Analysis.ConnectedLaplacianKernel
namespace CountingMatroid.Analysis.RayleighFixedKernel
end CountingMatroid.Analysis.RayleighFixedKernel
namespace CountingMatroid.Analysis.QuadraticSignatureHyperplane
end CountingMatroid.Analysis.QuadraticSignatureHyperplane
namespace CountingMatroid.Analysis.CubicExchangeCut
end CountingMatroid.Analysis.CubicExchangeCut
namespace CountingMatroid.Analysis.CubicThirdDerivativeSupport
end CountingMatroid.Analysis.CubicThirdDerivativeSupport
namespace CountingMatroid.Analysis.NonnegativeDirectionalMConvexSupport
end CountingMatroid.Analysis.NonnegativeDirectionalMConvexSupport
namespace CountingMatroid.Analysis.LinearSubstitutionHessian
end CountingMatroid.Analysis.LinearSubstitutionHessian
namespace CountingMatroid.Analysis.LinearPolynomialChainRule
end CountingMatroid.Analysis.LinearPolynomialChainRule
namespace CountingMatroid.Analysis.PairedRankValue
end CountingMatroid.Analysis.PairedRankValue
section

set_option autoImplicit false

/-! Exact coefficient calculus for the existing conditioned descendants.
The calculations below account for ordinary-pair extraction and retained
coordinate relabelling; operational rank-weight identities are separate. -/

namespace CountingMatroid.Analysis.ConditionalDefectExtractionCoefficients

open CountingMatroid.Model
open CountingMatroid.Analysis.ConditionalDefectCoefficients
open CountingMatroid.Analysis.ConditionalDefectQuadratics
open CountingMatroid.Analysis.RankWeightQuadraticSignature
open CountingMatroid.Analysis.DefectPartitionQuadraticExtraction
open scoped BigOperators



































/-- INTERNAL: Extracting a zero remaining homogenizer exponent after n
homogenizing derivatives contributes exactly n!.
TEXLINE: main.tex:354-367 -/
theorem homogenizer_derivative_coefficient {α : Type} [DecidableEq α]
    (j : α) (g : MvPolynomial α ℚ) (d : α →₀ ℕ) (hd : d j = 0) (m : ℕ) :
    ((MvPolynomial.pderiv j)^[m] g).coeff d =
      g.coeff (d + Finsupp.single j m) * (m.factorial : ℚ) := by
  induction m generalizing g with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih, MvPolynomial.coeff_pderiv]
    have hexp : d + Finsupp.single j m + Finsupp.single j 1 =
        d + Finsupp.single j (m + 1) := by
      rw [add_assoc, ← Finsupp.single_add]
    rw [hexp]
    simp [Finsupp.add_apply, hd, Nat.factorial_succ]
    ring








end CountingMatroid.Analysis.ConditionalDefectExtractionCoefficients

end
set_option autoImplicit false

/-! Exact normalization and rank correspondence for the omitted-label Tutte
slice and its slot extraction. These identities do not assume coefficient
identification for the final transport Hessian. -/
namespace CountingMatroid.Analysis.OmittedTutteNormalization
end CountingMatroid.Analysis.OmittedTutteNormalization
open CountingMatroid CountingMatroid.Analysis CountingMatroid.Analysis.OmittedTutteNormalization
open CountingMatroid.Model
open CountingMatroid.Analysis.RankWeightQuadraticSignature
open CountingMatroid.Analysis.ConditionalDefectExtractionCoefficients
open CountingMatroid.Analysis.DefectPartitionQuadraticExtraction
open scoped BigOperators

/-- INTERNAL: Normalized homogenizer extraction retains exactly the half-ground subsets,
with the derivative multiplicity cancelled.
TEXLINE: main.tex:354-367 -/
lemma solution {α : Type} [Fintype α] [DecidableEq α]
    (N : Matroid α) (q : ℚ) (m : ℕ) (hcard : Fintype.card α = 2 * m)
    (d : α →₀ ℕ) :
    (MvPolynomial.C (q ^ m / (m.factorial : ℚ)) *
      linearSubstitution (fun s t => if s = some t then 1 else 0)
        ((MvPolynomial.pderiv none)^[m] (tuttePolynomial N q))).coeff d =
      ∑ A : Finset α, if A.card = m ∧ labelExponent A = d then
        q ^ m * (q ^ (N.eRk (A : Set α)).toNat)⁻¹ else 0 := by
  classical
  rw [MvPolynomial.coeff_C_mul, restriction_coefficient _ (Option.some_injective α),
    homogenizer_derivative_coefficient _ _ _
      (Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨e, he⟩; cases he))]
  have hf : (m.factorial : ℚ) ≠ 0 := by positivity
  have hcancel : q ^ m / (m.factorial : ℚ) *
      ((tuttePolynomial N q).coeff (d.mapDomain Option.some + Finsupp.single none m) *
        (m.factorial : ℚ)) =
      q ^ m * (tuttePolynomial N q).coeff (d.mapDomain Option.some + Finsupp.single none m) := by
    field_simp
  rw [hcancel, tuttePolynomial, MvPolynomial.coeff_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro A _
  rw [tutte_term_monomial, MvPolynomial.coeff_monomial]
  have heq :
      (labelExponent A).mapDomain Option.some + Finsupp.single none (Fintype.card α - A.card) =
        d.mapDomain Option.some + Finsupp.single none m ↔ A.card = m ∧ labelExponent A = d := by
    constructor
    · intro h
      have hz (v : α →₀ ℕ) : (v.mapDomain Option.some) none = 0 :=
        Finsupp.mapDomain_of_notMem_range v none (by rintro ⟨e, he⟩; cases he)
      have hn := DFunLike.congr_fun h none
      simp only [Finsupp.add_apply, Finsupp.single_eq_same, hz, zero_add] at hn
      have hle := Finset.card_le_univ A
      have ha : A.card = m := by omega
      refine ⟨ha, ?_⟩
      ext e
      have hs := DFunLike.congr_fun h (some e)
      simpa [Finsupp.mapDomain_apply (Option.some_injective α), Finsupp.single_apply] using hs
    · rintro ⟨ha, rfl⟩
      rw [ha, hcard, show 2 * m - m = m by omega]
  simp only [heq]
  split_ifs <;> simp
