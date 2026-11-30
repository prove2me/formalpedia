-- Prove2me | solution 1 for CountingMatroid.Analysis.ConditionalLeafClassifier.conditional_leaf_classifier
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-10-24T15:56:53.361472+00:00
-- url     : https://prove2.me/submissions/0a27b8de-9cf7-43e3-8382-8e9206a4fee1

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
import Definitions.hex_ce.hex_ee.Def_CountingMatroidSupport_MarkovChains_Chains_Metropolis
import Definitions.hex_c9.hex_80.Def_CountingMatroidSupport_MarkovChains_Techniques_Dirichlet
import Definitions.hex_89.hex_55.Def_CountingMatroidSupport_Probability_Bilinear
import Definitions.hex_72.hex_4d.Def_CountingMatroidSupport_Probability_FinDist
import Definitions.hex_97.hex_b0.Def_CountingMatroidSupport_Probability_FinDistFunctional
import Definitions.hex_94.hex_bb.Def_CountingMatroid_Analysis_AnnealingPartitionDrift
import Definitions.hex_cf.hex_66.Def_CountingMatroid_Analysis_BalancedCliqueFlow
import Definitions.hex_30.hex_e3.Def_CountingMatroid_Analysis_BoundedRunPhase
import Definitions.hex_47.hex_3d.Def_CountingMatroid_Analysis_BoundedRunPhaseHistory
import Definitions.hex_a6.hex_70.Def_CountingMatroid_Analysis_BoundedRunPhaseWork
import Definitions.hex_b6.hex_b6.Def_CountingMatroid_Analysis_ConditionalDefectCoefficients
import Definitions.hex_0e.hex_95.Def_CountingMatroid_Analysis_ConditionalDefectExtractionCoefficients
import Definitions.hex_d9.hex_f2.Def_CountingMatroid_Analysis_ConditionalDefectQuadratics
import Definitions.hex_7b.hex_1b.Def_CountingMatroid_Analysis_ConditionalTransversalSlots
import Definitions.hex_b8.hex_d3.Def_CountingMatroid_Analysis_CubicTensorContraction
import Definitions.hex_fe.hex_73.Def_CountingMatroid_Analysis_DefectPartitionPositive
import Definitions.hex_d0.hex_d4.Def_CountingMatroid_Analysis_DefectPartitionQuadraticConstruction
import Definitions.hex_40.hex_28.Def_CountingMatroid_Analysis_DefectSlotConservation
import Definitions.hex_2e.hex_79.Def_CountingMatroid_Analysis_DefectSlotSplitSignature
import Definitions.hex_9b.hex_1b.Def_CountingMatroid_Analysis_EmbeddedFlow
import Definitions.hex_5e.hex_97.Def_CountingMatroid_Analysis_EmpiricalPhaseCertificate
import Definitions.hex_e9.hex_97.Def_CountingMatroid_Analysis_EstimateMedianResource
import Definitions.hex_af.hex_09.Def_CountingMatroid_Analysis_ExchangeFlowEnergy
import Definitions.hex_da.hex_a5.Def_CountingMatroid_Analysis_FinishPhaseEmpiricalUpdate
import Definitions.hex_6b.hex_08.Def_CountingMatroid_Analysis_FinishPhaseWork
import Definitions.hex_73.hex_0c.Def_CountingMatroid_Analysis_FirstPhaseFailure
import Definitions.hex_e5.hex_43.Def_CountingMatroid_Analysis_IdealExchangeChain
import Definitions.hex_b3.hex_06.Def_CountingMatroid_Analysis_InitialMultipliersGood
import Definitions.hex_ff.hex_0f.Def_CountingMatroid_Analysis_LeafCliqueFlow
import Definitions.hex_87.hex_3b.Def_CountingMatroid_Analysis_LorentzianDirectionalSignature
import Definitions.hex_eb.hex_88.Def_CountingMatroid_Analysis_ObservableProjection
import Definitions.hex_40.hex_f0.Def_CountingMatroid_Analysis_ObservableVarianceDecomposition
import Definitions.hex_95.hex_a7.Def_CountingMatroid_Analysis_ObservePhaseWork
import Definitions.hex_71.hex_c2.Def_CountingMatroid_Analysis_OmittedRankWeightPolynomial
import Definitions.hex_36.hex_8e.Def_CountingMatroid_Analysis_OmittedSlotCoefficientFormula
import Definitions.hex_dd.hex_c2.Def_CountingMatroid_Analysis_OmittedSlotQuadratic
import Definitions.hex_11.hex_8d.Def_CountingMatroid_Analysis_OmittedTutteNormalization
import Definitions.hex_17.hex_53.Def_CountingMatroid_Analysis_PhaseChainWork
import Definitions.hex_47.hex_42.Def_CountingMatroid_Analysis_PhaseMeanCertificate
import Definitions.hex_b9.hex_5e.Def_CountingMatroid_Analysis_PhaseResourcePrimitives
import Definitions.hex_99.hex_5e.Def_CountingMatroid_Analysis_QuadraticNonpositiveHyperplane
import Definitions.hex_69.hex_fb.Def_CountingMatroid_Analysis_RankWeightQuadraticSignature
import Definitions.hex_9a.hex_a9.Def_CountingMatroid_Analysis_RankWeightSupportExchange
import Definitions.hex_66.hex_01.Def_CountingMatroid_Analysis_RationalHeight
import Definitions.hex_c6.hex_51.Def_CountingMatroid_Analysis_RelativeObservationBounds
import Definitions.hex_7f.hex_eb.Def_CountingMatroid_Analysis_ScheduleConfidence
import Definitions.hex_4e.hex_02.Def_CountingMatroid_Analysis_ScheduleOpeningCost
import Definitions.hex_86.hex_25.Def_CountingMatroid_Analysis_ScheduleThermalSetupCost
import Definitions.hex_7f.hex_8f.Def_CountingMatroid_Analysis_SlotBlockSignature
import Definitions.hex_d5.hex_78.Def_CountingMatroid_Analysis_SlotDemandPairing
import Definitions.hex_51.hex_56.Def_CountingMatroid_Analysis_SlotDemandRecursion
import Definitions.hex_f5.hex_ec.Def_CountingMatroid_Analysis_SquarefreeCoordinateHessian
import Definitions.hex_62.hex_59.Def_CountingMatroid_Analysis_StationaryMeanIdentities
import Definitions.hex_c6.hex_3c.Def_CountingMatroid_Analysis_ThreePairSignatureSchur
import Definitions.hex_5a.hex_16.Def_CountingMatroid_Analysis_TransversalClassPartition
import Definitions.hex_4e.hex_0d.Def_CountingMatroid_Analysis_TransversalEventMean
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
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.QuadraticDiscriminant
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
import Theorems.hex_da.hex_9b.Thm_CountingMatroid_Analysis_ConditionalTransversalSlots_conditional_leaf_respects
import Theorems.hex_d9.hex_3b.Thm_CountingMatroid_Analysis_ConditionalTransversalSlots_root_completion_iff
import Theorems.hex_e8.hex_24.Thm_CountingMatroid_Analysis_InitialMultipliersGood_classify_defect_iff

namespace CountingMatroid.Analysis.SlotOmissionPatternCharacterization
end CountingMatroid.Analysis.SlotOmissionPatternCharacterization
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
namespace CountingMatroid.Analysis.GreedyRankCorrect
end CountingMatroid.Analysis.GreedyRankCorrect
namespace Arlib
end Arlib
namespace CountingMatroid.Interface
end CountingMatroid.Interface
namespace CountingMatroid.Meta
end CountingMatroid.Meta
namespace CountingMatroid.Analysis.TransversalRankBridge
end CountingMatroid.Analysis.TransversalRankBridge
namespace CountingMatroid.Analysis.PairedRankValue
end CountingMatroid.Analysis.PairedRankValue
namespace CountingMatroid.Analysis.SignatureOrthogonalNonpositive
end CountingMatroid.Analysis.SignatureOrthogonalNonpositive
namespace CountingMatroid.Analysis.TypeMassLowerBounds
end CountingMatroid.Analysis.TypeMassLowerBounds
namespace CountingMatroid.Analysis.BoundedRunResourceEnvelope
end CountingMatroid.Analysis.BoundedRunResourceEnvelope
namespace CountingMatroid.Analysis.BoundedRunOtherSteps
end CountingMatroid.Analysis.BoundedRunOtherSteps
namespace CountingMatroid.Analysis.ScheduleOtherStepsEnvelope
end CountingMatroid.Analysis.ScheduleOtherStepsEnvelope
namespace CountingMatroid.Analysis.LeastHalvingsCost
end CountingMatroid.Analysis.LeastHalvingsCost
namespace CountingMatroid.Analysis
end CountingMatroid.Analysis
namespace CountingMatroid.Analysis.RestartPhaseWork
end CountingMatroid.Analysis.RestartPhaseWork
namespace CountingMatroid.Analysis.BoundedRunPhase
end CountingMatroid.Analysis.BoundedRunPhase
namespace CountingMatroid.Analysis.FinishPhaseWeightsSize
end CountingMatroid.Analysis.FinishPhaseWeightsSize
namespace CountingMatroid.Analysis.BoundedRunOracleCalls
end CountingMatroid.Analysis.BoundedRunOracleCalls
namespace CountingMatroid.Analysis.ResourceBound
end CountingMatroid.Analysis.ResourceBound
namespace CountingMatroid.Analysis.ExchangeProposalGeometry
end CountingMatroid.Analysis.ExchangeProposalGeometry
namespace CountingMatroid.Analysis.SlotLeafGeometry
end CountingMatroid.Analysis.SlotLeafGeometry
namespace CountingMatroid.Analysis.ConditionalLeafClassifier
end CountingMatroid.Analysis.ConditionalLeafClassifier
section


set_option autoImplicit false

/-!
The fixed labels and ordinary slots for a conditional transversal split.
The completion predicates below connect the paper's slot recursion to the
existing assignment-indexed transversal sums.
-/

namespace CountingMatroid.Analysis.ConditionalTransversalSlots

open Classical
open CountingMatroid.Model CountingMatroid.Program
open CountingMatroid.Analysis.ConditionalDefectCoefficients
open CountingMatroid.Analysis.TransversalPartition
open CountingMatroid.Analysis.DefectSlotSplitSignature
open CountingMatroid.Analysis.SlotDemandRecursion





/-- INTERNAL: Membership in the fixed labels records precisely a prescribed bit.
TEXLINE: main.tex:810-817 -/
theorem mem_fixed_labels {n : ℕ} (σ : Assignment n) (i : Fin n) (b : Bool) :
    (i, b) ∈ fixedLabels σ ↔ σ i = some b := by
  classical
  cases h : σ i <;> simp [fixedLabels, h]























end CountingMatroid.Analysis.ConditionalTransversalSlots

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* 2026-10-09 · proved · exact root completion/total and doubled-slot defect-coefficient bridges, root admissibility, terminal hole-set shape, and assignment-respecting terminal vertices. All declarations are proved without new assumptions.
-/

end
set_option autoImplicit false

/-!
The operational classifier bridge at the terminal cliques of conditional
transversal transport. The ordinary-hole case is an ordered defect and the
branching-pair-hole case is an encoded transversal. A local classifier-fold
invariant proves its forward classification without a downstream import cycle.
-/

namespace CountingMatroid.Analysis.ConditionalLeafClassifier
end CountingMatroid.Analysis.ConditionalLeafClassifier
open CountingMatroid CountingMatroid.Analysis CountingMatroid.Analysis.ConditionalLeafClassifier

open CountingMatroid.Model CountingMatroid.Program
open CountingMatroid.Analysis.ConditionalDefectCoefficients
open CountingMatroid.Analysis.ConditionalTransversalSlots
open CountingMatroid.Analysis.LeafCliqueFlow
open CountingMatroid.Analysis.TransversalPartition

/-- INTERNAL: Classify the actual terminal vertex from the displayed-hole
shape of a conditional transversal demand tree.
TEXLINE: main.tex:670-674,810-826 -/
theorem solution {n : ℕ} (σ : Assignment n) (k : Fin n)
    (hk : σ k = none) (choices : Fin n → Bool) (R : PairedSet n)
    (hR : R = {(k, false), (k, true)} ∪
      (ordinarySlots σ k).image (fun t => (t, choices t))) (hole : R) :
    (classifyState (leafVertex (fixedLabels σ) R hole)).val =
      if hole.val.1 = k then .transversal else .defect hole.val.1 k := by
  classical
  have hrespect := conditional_leaf_respects σ k hk choices R hR hole
  by_cases hbranch : hole.val.1 = k
  · rw [if_pos hbranch]
    have hholeeq : hole.val = (k, hole.val.2) := Prod.ext hbranch rfl
    have hnot : hole.val ∉ (ordinarySlots σ k).image (fun t => (t, choices t)) := by
      rintro hm
      obtain ⟨t, ht, he⟩ := Finset.mem_image.mp hm
      have htk : t = k := (congrArg Prod.fst he).trans hbranch
      exact ((mem_ordinary_slots σ k t).mp ht).2 htk
    have hcompletion : DefectSlotSplitSignature.SlotCompletion (fixedLabels σ)
        {(k, false), (k, true)} (ordinarySlots σ k) (k, hole.val.2)
          (leafVertex (fixedLabels σ) R hole) := by
      refine ⟨choices, ?_⟩
      simp only [leafVertex, hR, Finset.erase_union_distrib, Finset.erase_eq_of_notMem hnot]
      rw [hholeeq, Finset.union_assoc]
    obtain ⟨A, _, hencode⟩ := (root_completion_iff σ k hk (!hole.val.2) _).mp
      (by simpa only [Bool.not_not] using hcompletion)
    rw [hencode]
    let step := fun (acc : Option (Fin n) × Option (Fin n) × Bool) (i : Fin n) => do
      let x ← CountingMatroid.Model.Operations.containsPaired (transversalState A) (i, false)
      let y ← CountingMatroid.Model.Operations.containsPaired (transversalState A) (i, true)
      if x then
        if y then
          let seen ← CountingMatroid.Model.Operations.isSome acc.2.1
          if seen then pure (acc.1, acc.2.1, true)
          else pure (acc.1, some i, acc.2.2)
        else pure acc
      else
        if y then pure acc
        else
          let seen ← CountingMatroid.Model.Operations.isSome acc.1
          if seen then pure (acc.1, acc.2.1, true)
          else pure (some i, acc.2.1, acc.2.2)
    have hstep (acc : Option (Fin n) × Option (Fin n) × Bool) (i : Fin n) :
        (step acc i).val = acc := by
      by_cases hi : i ∈ A <;>
        simp [step, CountingMatroid.Model.Operations.containsPaired, transversalState, hi]
    have hfold (l : List (Fin n)) (acc : Option (Fin n) × Option (Fin n) × Bool) :
        (Arlib.Computation.Charged.foldl step l acc).val = acc := by
      induction l generalizing acc with
      | nil => rfl
      | cons i l ih => rw [Arlib.Computation.Charged.val_foldl_cons, hstep, ih]
    unfold CountingMatroid.Program.classifyState
    change ((do
      let result ← Arlib.Computation.Charged.foldl step (List.finRange n) (none, none, false)
      if result.2.2 then pure .invalid else
        match result.1, result.2.1 with
        | none, none => pure .transversal
        | some i, some j => do
            let diagonal ← CountingMatroid.Model.Operations.indexEqual i j
            if diagonal then pure .invalid else pure (.defect i j)
        | _, _ => pure .invalid) :
          Arlib.Computation.Charged CountingMatroid.Model.Operations.Op
            CountingMatroid.Model.Operations.Cell (StateKind n)).val = _
    simp [hfold]
  · rw [if_neg hbranch]
    apply (InitialMultipliersGood.classify_defect_iff _ ⟨hole.val.1, k, hbranch⟩).mpr
    -- Concrete route: hR and hole.property identify the removed label as
    -- (hole.1, choices hole.1), with hole.1 an ordinary slot. Thus exactly
    -- that pair is empty and exactly k is full; all other pairs are single.
    have hhole : hole.val ∈ {(k, false), (k, true)} ∪
        (ordinarySlots σ k).image (fun t => (t, choices t)) := by
      rw [← hR]
      exact hole.property
    have hchosen : hole.val = (hole.val.1, choices hole.val.1) ∧
        hole.val.1 ∈ ordinarySlots σ k := by
      rcases Finset.mem_union.mp hhole with hm | hm
      · rcases Finset.mem_insert.mp hm with he | he
        · exact False.elim (hbranch (congrArg Prod.fst he))
        · exact False.elim (hbranch (congrArg Prod.fst (Finset.mem_singleton.mp he)))
      · obtain ⟨t, ht, he⟩ := Finset.mem_image.mp hm
        have hfirst : t = hole.val.1 := congrArg Prod.fst he
        subst t
        exact ⟨he.symm, ht⟩
    obtain ⟨hhσ, hhne⟩ := (mem_ordinary_slots σ k hole.val.1).mp hchosen.2
    have hmem (i : Fin n) (b : Bool) :
        (i, b) ∈ leafVertex (fixedLabels σ) R hole ↔
        σ i = some b ∨
          ((i, b) ≠ hole.val ∧ (i = k ∨
            (σ i = none ∧ i ≠ k ∧ choices i = b))) := by
      simp only [leafVertex, Finset.mem_union, mem_fixed_labels, Finset.mem_erase, hR]
      have him : (i, b) ∈ (ordinarySlots σ k).image (fun t => (t, choices t)) ↔
          σ i = none ∧ i ≠ k ∧ choices i = b := by
        simp [mem_ordinary_slots, and_assoc]
      rw [him]
      cases b <;> simp
    constructor <;> intro i
    all_goals
      simp only [DefectIndex.emptyPair, DefectIndex.fullPair]
      rw [hmem, hmem, hchosen.1]
      by_cases hik : i = k
      · subst i
        simp [hk, hbranch, Ne.symm hbranch]
      · by_cases hih : i = hole.val.1
        · subst i
          cases choices hole.val.1 <;> simp [hhσ, hbranch]
        · cases hσ : σ i with
          | none => cases choices i <;> simp [hσ, hik, hih]
          | some c => cases c <;> simp [hσ, hik, hih]
