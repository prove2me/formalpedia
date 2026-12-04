-- Prove2me | solution 1 for OAI.Computability.VPVNP.Crossing.integral_shifted_crossing
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T19:17:08.268073+00:00
-- url     : https://prove2.me/submissions/9771efbb-0120-4792-adf5-2d585253d7b1

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Fin
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Int.Star
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Squarefree
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.CliffordAlgebra.Fold
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Logic.Equiv.Nat
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.Hom.PowersetCard
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Order.Field
import Definitions.hex_3d.hex_a0.Def_OAIQ684E004

section
-- module Solutions.OAIQ684.FockCircuits_Exterior
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
attribute [-simp] _root_.Lemmata.FockCircuits.FiniteIdentity.finiteVector_apply _root_.Lemmata.FockCircuits.FiniteIdentity.kernel_add _root_.Lemmata.FockCircuits.FiniteIdentity.kernel_smul _root_.Lemmata.FockCircuits.FiniteIdentity.leftInclusion_generator _root_.Lemmata.FockCircuits.FiniteIdentity.leftInclusion_ι _root_.Lemmata.FockCircuits.FiniteIdentity.leftParticle_single _root_.Lemmata.FockCircuits.FiniteIdentity.realize_single _root_.Lemmata.FockCircuits.FiniteIdentity.rightParticle_leftVector _root_.Lemmata.FockCircuits.FiniteIdentity.rightParticle_rightVector _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_kernel _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_left _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_right _root_.Lemmata.FockCircuits.FiniteIdentity.substitution_single _root_.Lemmata.FockCircuits.Fock.augmentation_createVector _root_.Lemmata.FockCircuits.Fock.augmentation_ι _root_.Lemmata.FockCircuits.Fock.basis_empty _root_.Lemmata.FockCircuits.Fock.basis_singleton _root_.Lemmata.FockCircuits.Fock.contractVector_contractVector_self _root_.Lemmata.FockCircuits.Fock.contractVector_one _root_.Lemmata.FockCircuits.Fock.contractVector_single _root_.Lemmata.FockCircuits.Fock.contractionLinear_apply _root_.Lemmata.FockCircuits.Fock.coordinateDual_single _root_.Lemmata.FockCircuits.Fock.createVector_apply _root_.Lemmata.FockCircuits.Fock.createVector_createVector_self _root_.Lemmata.FockCircuits.Fock.createVector_single _root_.Lemmata.FockCircuits.Fock.creationLinear_apply _root_.Lemmata.FockCircuits.Fock.normalList_cons _root_.Lemmata.FockCircuits.Fock.normalList_nil _root_.Lemmata.FockCircuits.Fock.normalPair_one _root_.Lemmata.FockCircuits.Fock.polynomialCoordinates_coeff _root_.Lemmata.FockCircuits.Fock.polynomialCoordinates_single _root_.Lemmata.FockCircuits.Fock.wickDerivative_cons _root_.Lemmata.FockCircuits.Fock.wickDerivative_nil _root_.Lemmata.FockCircuits.Matching.evaluate_cons _root_.Lemmata.FockCircuits.Matching.evaluate_nil _root_.Lemmata.FockCircuits.TwoColour.kernel_succ _root_.Lemmata.FockCircuits.TwoColour.kernel_zero _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

section

set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits

namespace Fock

variable (R : Type*) [CommRing R]

theorem generator_anticommute (i j : ℕ) :
    generator R i * generator R j + generator R j * generator R i = 0 :=
  ExteriorAlgebra.ι_add_mul_swap _ _

theorem contract_create (i j : ℕ) (x : Fock R) :
    contract R i (create R j x) =
      (if i = j then x else 0) - create R j (contract R i x) := by
  change CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (OneParticle R)))
    (Finsupp.lapply i) (ExteriorAlgebra.ι R (Finsupp.single j 1) * x) = _
  rw [CliffordAlgebra.contractLeft_ι_mul]
  by_cases hij : i = j
  · subst j
    simp [Finsupp.lapply, create, generator, contract]
  · simp [Finsupp.lapply, hij, create, generator, contract]

@[simp] theorem contract_generator (i j : ℕ) :
    contract R i (generator R j) = if i = j then 1 else 0 := by
  simpa only [create_apply, mul_one, contract_one, mul_zero, sub_zero] using
    contract_create R i j (1 : Fock R)

end Fock

end Lemmata.FockCircuits
end
end

section
-- module Solutions.OAIQ684.FockCircuits_BasisAction
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
attribute [-simp] _root_.Lemmata.FockCircuits.FiniteIdentity.finiteVector_apply _root_.Lemmata.FockCircuits.FiniteIdentity.kernel_add _root_.Lemmata.FockCircuits.FiniteIdentity.kernel_smul _root_.Lemmata.FockCircuits.FiniteIdentity.leftInclusion_generator _root_.Lemmata.FockCircuits.FiniteIdentity.leftInclusion_ι _root_.Lemmata.FockCircuits.FiniteIdentity.leftParticle_single _root_.Lemmata.FockCircuits.FiniteIdentity.realize_single _root_.Lemmata.FockCircuits.FiniteIdentity.rightParticle_leftVector _root_.Lemmata.FockCircuits.FiniteIdentity.rightParticle_rightVector _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_kernel _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_left _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_right _root_.Lemmata.FockCircuits.FiniteIdentity.substitution_single _root_.Lemmata.FockCircuits.Fock.augmentation_createVector _root_.Lemmata.FockCircuits.Fock.augmentation_ι _root_.Lemmata.FockCircuits.Fock.contractVector_contractVector_self _root_.Lemmata.FockCircuits.Fock.contractVector_one _root_.Lemmata.FockCircuits.Fock.contractVector_single _root_.Lemmata.FockCircuits.Fock.contractionLinear_apply _root_.Lemmata.FockCircuits.Fock.coordinateDual_single _root_.Lemmata.FockCircuits.Fock.createVector_apply _root_.Lemmata.FockCircuits.Fock.createVector_createVector_self _root_.Lemmata.FockCircuits.Fock.createVector_single _root_.Lemmata.FockCircuits.Fock.creationLinear_apply _root_.Lemmata.FockCircuits.Fock.normalList_cons _root_.Lemmata.FockCircuits.Fock.normalList_nil _root_.Lemmata.FockCircuits.Fock.normalPair_one _root_.Lemmata.FockCircuits.Fock.polynomialCoordinates_coeff _root_.Lemmata.FockCircuits.Fock.polynomialCoordinates_single _root_.Lemmata.FockCircuits.Fock.wickDerivative_cons _root_.Lemmata.FockCircuits.Fock.wickDerivative_nil _root_.Lemmata.FockCircuits.Matching.evaluate_cons _root_.Lemmata.FockCircuits.Matching.evaluate_nil _root_.Lemmata.FockCircuits.TwoColour.kernel_succ _root_.Lemmata.FockCircuits.TwoColour.kernel_zero _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

section

set_option autoImplicit false

namespace Lemmata.FockCircuits.Fock

variable (R : Type*) [CommRing R]

theorem exteriorBasis_eq_sorted_prod {M ι : Type*} [AddCommGroup M] [Module R M]
    [LinearOrder ι] (b : Module.Basis ι R M) (I : Finset ι) :
    b.ExteriorAlgebra I =
      (I.sort.map fun i => ExteriorAlgebra.ι R (b i)).prod := by
  rw [ExteriorAlgebra.basis_apply]
  change ExteriorAlgebra.ιMulti R I.card (fun j => b (I.orderEmbOfFin rfl j)) = _
  rw [ExteriorAlgebra.ιMulti_apply,
    List.ofFn_comp' (I.orderEmbOfFin rfl) (fun i => ExteriorAlgebra.ι R (b i))]
  have hsort : List.ofFn (I.orderEmbOfFin rfl) = I.sort := by
    rw [List.ofFn_eq_map]
    exact Finset.listMap_orderEmbOfFin_finRange I rfl
  rw [hsort]

theorem basis_eq_sorted_prod (I : Finset ℕ) :
    basis R I = (I.sort.map (generator R)).prod := by
  change (Finsupp.basisSingleOne : Module.Basis ℕ R (OneParticle R)).ExteriorAlgebra I =
    (I.sort.map fun i => ExteriorAlgebra.ι R (Finsupp.single i 1)).prod
  simpa only [Finsupp.coe_basisSingleOne] using
    exteriorBasis_eq_sorted_prod R
      (Finsupp.basisSingleOne : Module.Basis ℕ R (OneParticle R)) I

theorem basis_mul_of_not_disjoint {I J : Finset ℕ} (h : ¬Disjoint I J) :
    basis R I * basis R J = 0 := by
  exact ExteriorAlgebra.basis_mul_of_not_disjoint
    (Finsupp.basisSingleOne : Module.Basis ℕ R (OneParticle R))
    (Set.powersetCard.ofCard (s := I) rfl) (Set.powersetCard.ofCard (s := J) rfl) h

theorem basis_mul_of_disjoint {I J : Finset ℕ} (h : Disjoint I J) :
    ∃ ε : ℤˣ, basis R I * basis R J = ε • basis R (I ∪ J) := by
  have hd : Disjoint
      (Set.powersetCard.ofCard (s := I) rfl).val
      (Set.powersetCard.ofCard (s := J) rfl).val := h
  refine ⟨(Set.powersetCard.permOfDisjoint hd).sign, ?_⟩
  simpa only [basis, Set.powersetCard.coe_disjUnion, Finset.disjUnion_eq_union,
    Set.powersetCard.val_ofCard] using
    ExteriorAlgebra.basis_mul_of_disjoint
      (Finsupp.basisSingleOne : Module.Basis ℕ R (OneParticle R))
      (Set.powersetCard.ofCard (s := I) rfl)
      (Set.powersetCard.ofCard (s := J) rfl) hd

theorem create_basis_of_mem {i : ℕ} {I : Finset ℕ} (hi : i ∈ I) :
    create R i (basis R I) = 0 := by
  rw [create_apply, ← basis_singleton]
  exact basis_mul_of_not_disjoint R (by simpa using hi)

theorem create_basis_of_not_mem {i : ℕ} {I : Finset ℕ} (hi : i ∉ I) :
    ∃ ε : ℤˣ, create R i (basis R I) = ε • basis R (insert i I) := by
  obtain ⟨ε, hε⟩ := basis_mul_of_disjoint R
    (I := {i}) (J := I) (by simpa using hi)
  exact ⟨ε, by simpa only [basis_singleton, create_apply, Finset.singleton_union] using hε⟩

theorem contract_basis_of_not_mem {i : ℕ} {I : Finset ℕ} (hi : i ∉ I) :
    contract R i (basis R I) = 0 := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert j I hj ih =>
    have hiI : i ∉ I := fun h => hi (Finset.mem_insert_of_mem h)
    have hij : i ≠ j := by
      intro h
      apply hi
      simp [h]
    obtain ⟨ε, hε⟩ := create_basis_of_not_mem R hj
    have hb : basis R (insert j I) = ε⁻¹ • create R j (basis R I) := by
      rw [hε]
      exact (inv_smul_smul ε (basis R (insert j I))).symm
    rw [hb, Units.smul_def, map_zsmul, contract_create, ite_eq_right hij, ih hiI]
    simp

theorem contract_basis_of_mem {i : ℕ} {I : Finset ℕ} (hi : i ∈ I) :
    ∃ ε : ℤˣ, contract R i (basis R I) = ε • basis R (I.erase i) := by
  obtain ⟨ε, hε⟩ := create_basis_of_not_mem R (Finset.notMem_erase i I)
  have hb : basis R I = ε⁻¹ • create R i (basis R (I.erase i)) := by
    rw [hε, Finset.insert_erase hi]
    exact (inv_smul_smul ε (basis R I)).symm
  refine ⟨ε⁻¹, ?_⟩
  rw [hb, Units.smul_def, map_zsmul, contract_create]
  simp [contract_basis_of_not_mem R (Finset.notMem_erase i I), Units.smul_def]

end Lemmata.FockCircuits.Fock
end
end

section
-- module Solutions.OAIQ684.FockCircuits_Modes
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

section

set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits.Fock

variable (R : Type*) [CommRing R]

theorem createVector_anticommute (v w : OneParticle R) (x : Fock R) :
    createVector R v (createVector R w x) +
      createVector R w (createVector R v x) = 0 := by
  simp only [createVector_apply, ← mul_assoc, ← add_mul,
    ExteriorAlgebra.ι_add_mul_swap, zero_mul]

theorem contractVector_anticommute (v w : OneParticle R) (x : Fock R) :
    contractVector R v (contractVector R w x) +
      contractVector R w (contractVector R v x) = 0 := by
  have h := CliffordAlgebra.contractLeft_comm
    (Q := (0 : QuadraticForm R (OneParticle R)))
    (coordinateDual R v) (coordinateDual R w) x
  exact eq_neg_iff_add_eq_zero.mp h

theorem contractVector_createVector (v w : OneParticle R) (x : Fock R) :
    contractVector R v (createVector R w x) =
      coordinateDual R v w • x -
        createVector R w (contractVector R v x) := by
  exact CliffordAlgebra.contractLeft_ι_mul
    (coordinateDual R v) w x

theorem negative_mul_positive (m n k : ℕ) :
    negativeCoefficient m k * positiveCoefficient n k =
      contractionCoefficient m n * ((k + m).choose (m + n) : ℤ) := by
  have hc : (k + m).choose m * k.choose n =
      (m + n).choose m * (k + m).choose (m + n) := by
    simpa only [Nat.add_sub_cancel_right, Nat.add_sub_cancel_left, Nat.mul_comm] using
      (Nat.choose_mul (n := k + m) (k := m + n) (s := m) (Nat.le_add_right m n)).symm
  unfold negativeCoefficient positiveCoefficient contractionCoefficient
  simp only [mul_assoc]
  congr 1
  exact_mod_cast hc

end Lemmata.FockCircuits.Fock
end
end

section
-- module Solutions.OAIQ684.FockCircuits_Wick
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
attribute [-simp] _root_.Lemmata.FockCircuits.FiniteIdentity.finiteVector_apply _root_.Lemmata.FockCircuits.FiniteIdentity.kernel_add _root_.Lemmata.FockCircuits.FiniteIdentity.kernel_smul _root_.Lemmata.FockCircuits.FiniteIdentity.leftInclusion_generator _root_.Lemmata.FockCircuits.FiniteIdentity.leftInclusion_ι _root_.Lemmata.FockCircuits.FiniteIdentity.leftParticle_single _root_.Lemmata.FockCircuits.FiniteIdentity.realize_single _root_.Lemmata.FockCircuits.FiniteIdentity.rightParticle_leftVector _root_.Lemmata.FockCircuits.FiniteIdentity.rightParticle_rightVector _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_kernel _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_left _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_right _root_.Lemmata.FockCircuits.FiniteIdentity.substitution_single _root_.Lemmata.FockCircuits.Fock.augmentation_createVector _root_.Lemmata.FockCircuits.Fock.augmentation_ι _root_.Lemmata.FockCircuits.Fock.basis_empty _root_.Lemmata.FockCircuits.Fock.basis_singleton _root_.Lemmata.FockCircuits.Fock.contractionLinear_apply _root_.Lemmata.FockCircuits.Fock.creationLinear_apply _root_.Lemmata.FockCircuits.Fock.normalPair_one _root_.Lemmata.FockCircuits.Matching.evaluate_cons _root_.Lemmata.FockCircuits.Matching.evaluate_nil _root_.Lemmata.FockCircuits.TwoColour.kernel_succ _root_.Lemmata.FockCircuits.TwoColour.kernel_zero _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

section

set_option autoImplicit false

namespace Lemmata.FockCircuits.Fock

open scoped BigOperators

variable (R : Type*) [CommRing R]

theorem contractVector_normalList (v : OneParticle R)
    (L : List (OneParticle R × OneParticle R)) (x : Fock R) :
    contractVector R v (normalList R L x) = wickDerivative R v L x +
      (-1 : R) ^ L.length • normalList R L (contractVector R v x) := by
  induction L generalizing x with
  | nil => simp
  | cons a L ih =>
    have hs : (-1 : R) ^ L.length * (-1 : R) ^ L.length = 1 := by
      rw [← mul_pow]
      simp
    have hdd : contractVector R v (contractVector R a.2 x) =
        -contractVector R a.2 (contractVector R v x) :=
      eq_neg_iff_add_eq_zero.mpr (contractVector_anticommute R v a.2 x)
    simp only [normalList_cons, wickDerivative_cons, List.length_cons]
    rw [map_add, map_smul, contractVector_createVector, ih, ih, hdd]
    simp only [map_add, map_smul, map_neg, smul_add,
      smul_neg, smul_smul, pow_succ, mul_neg, mul_one, neg_mul, neg_smul,
      hs, one_smul]
    module

theorem wickDerivative_eq_sum (v : OneParticle R)
    (L : List (OneParticle R × OneParticle R)) (x : Fock R) :
    wickDerivative R v L x =
      ∑ j : Fin L.length, ((-1 : R) ^ (j : ℕ) * coordinateDual R v L[j].1) •
        normalList R (L.eraseIdx j) x := by
  classical
  induction L generalizing x with
  | nil => simp
  | cons a L ih =>
    rw [wickDerivative_cons, ih, ih]
    simp only [List.length_cons]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [Fin.getElem_fin, Fin.val_zero, pow_zero, one_mul, List.getElem_cons_zero,
      List.eraseIdx_cons_zero, Fin.val_succ, List.getElem_cons_succ,
      List.eraseIdx_cons_succ]
    calc
      _ = coordinateDual R v a.1 • normalList R L x +
          ∑ j : Fin L.length,
            (-createVector R a.1
              (((-1 : R) ^ (j : ℕ) * coordinateDual R v L[j].1) •
                normalList R (L.eraseIdx j) x) +
            (-1 : R) ^ L.length •
              (((-1 : R) ^ (j : ℕ) * coordinateDual R v L[j].1) •
                normalList R (L.eraseIdx j) (contractVector R a.2 x))) := by
        simp only [map_sum, Finset.smul_sum, Finset.sum_add_distrib,
          Finset.sum_neg_distrib]
        abel
      _ = _ := by
        congr 1
        apply Finset.sum_congr rfl
        intro j hj
        have hlen := List.length_eraseIdx_add_one j.isLt
        have hs : (-1 : R) ^ L.length =
            -(-1 : R) ^ (L.eraseIdx j).length := by
          calc
            _ = (-1 : R) ^ ((L.eraseIdx j).length + 1) :=
              congrArg (fun n : ℕ => (-1 : R) ^ n) hlen.symm
            _ = _ := by rw [pow_succ]; simp
        rw [hs, normalList_cons]
        simp only [Fin.getElem_fin, Fin.val_succ, List.getElem_cons_succ,
          map_smul, smul_add, smul_smul, pow_succ]
        module

end Lemmata.FockCircuits.Fock
end
end

section
-- module Solutions.OAIQ684.FockCircuits_Kernel
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
attribute [-simp] _root_.Lemmata.FockCircuits.FiniteIdentity.finiteVector_apply _root_.Lemmata.FockCircuits.FiniteIdentity.kernel_add _root_.Lemmata.FockCircuits.FiniteIdentity.kernel_smul _root_.Lemmata.FockCircuits.FiniteIdentity.leftInclusion_generator _root_.Lemmata.FockCircuits.FiniteIdentity.leftInclusion_ι _root_.Lemmata.FockCircuits.FiniteIdentity.leftParticle_single _root_.Lemmata.FockCircuits.FiniteIdentity.realize_single _root_.Lemmata.FockCircuits.FiniteIdentity.rightParticle_leftVector _root_.Lemmata.FockCircuits.FiniteIdentity.rightParticle_rightVector _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_kernel _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_left _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_right _root_.Lemmata.FockCircuits.FiniteIdentity.substitution_single _root_.Lemmata.FockCircuits.Fock.augmentation_createVector _root_.Lemmata.FockCircuits.Fock.augmentation_ι _root_.Lemmata.FockCircuits.Fock.basis_empty _root_.Lemmata.FockCircuits.Fock.basis_singleton _root_.Lemmata.FockCircuits.Fock.contractionLinear_apply _root_.Lemmata.FockCircuits.Fock.creationLinear_apply _root_.Lemmata.FockCircuits.Fock.normalPair_one _root_.Lemmata.FockCircuits.Matching.evaluate_cons _root_.Lemmata.FockCircuits.Matching.evaluate_nil _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

section

set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits.TwoColour

variable (R : Type*) [CommRing R]

private theorem generator_swap (i j : ℕ) :
    Fock.generator R i * Fock.generator R j =
      -(Fock.generator R j * Fock.generator R i) :=
  eq_neg_iff_add_eq_zero.mpr (Fock.generator_anticommute R i j)

theorem factor_commutes_generator (i j : ℕ) :
    factor R i * Fock.generator R j = Fock.generator R j * factor R i := by
  have h : (left R i * right R i) * Fock.generator R j =
      Fock.generator R j * (left R i * right R i) := by
    calc
      _ = left R i * (right R i * Fock.generator R j) := mul_assoc _ _ _
      _ = left R i * -(Fock.generator R j * right R i) := by
        rw [right, generator_swap]
      _ = -((left R i * Fock.generator R j) * right R i) := by
        simp only [mul_neg, mul_assoc]
      _ = Fock.generator R j * (left R i * right R i) := by
        rw [left, generator_swap]
        simp only [neg_mul, neg_neg, mul_assoc]
  simp only [factor, add_mul, mul_add, one_mul, mul_one, h]

theorem factor_commutes_right (i j : ℕ) :
    factor R i * right R j = right R j * factor R i :=
  factor_commutes_generator R i (2 * j + 1)

@[simp] theorem right_mul_factor (i : ℕ) : right R i * factor R i = right R i := by
  have h : right R i * (left R i * right R i) = 0 := by
    rw [← mul_assoc, right, left, generator_swap]
    simp only [neg_mul, mul_assoc, Fock.generator_sq, mul_zero, neg_zero]
  simp only [factor, mul_add, mul_one, h, add_zero]

theorem contract_left_right (i j : ℕ) (x : Fock R) :
    Fock.contract R (2 * i) (right R j * x) =
      -(right R j * Fock.contract R (2 * i) x) := by
  have h : 2 * i ≠ 2 * j + 1 := by omega
  simpa only [Fock.create_apply, right, h, ite_false, if_false, zero_sub] using
    Fock.contract_create R (2 * i) (2 * j + 1) x

theorem contract_factor (i j : ℕ) (x : Fock R) :
    Fock.contract R (2 * i) (factor R j * x) =
      (if i = j then right R j * x else 0) +
        factor R j * Fock.contract R (2 * i) x := by
  have heq : 2 * i = 2 * j ↔ i = j := by omega
  have h := Fock.contract_create R (2 * i) (2 * j)
    (right R j * x)
  simp only [Fock.create_apply, heq, contract_left_right, mul_neg] at h
  simp only [factor, add_mul, one_mul, map_add, mul_assoc, left]
  rw [h]
  by_cases hij : i = j <;> simp only [hij, ite_true, if_true, ite_false, if_false] <;> noncomm_ring

theorem contract_kernel_of_le (N i : ℕ) (hNi : N ≤ i) :
    Fock.contract R (2 * i) (kernel R N) = 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [kernel_succ, contract_factor]
    have hne : i ≠ N := by omega
    simp only [hne, ite_false, if_false, ih (by omega), mul_zero, add_zero]

theorem contract_kernel (N i : ℕ) (hiN : i < N) :
    Fock.contract R (2 * i) (kernel R N) = right R i * kernel R N := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [kernel_succ, contract_factor]
    by_cases hi : i = N
    · subst i
      rw [ite_eq_left rfl, contract_kernel_of_le R N N le_rfl]
      simp only [mul_zero, add_zero, ← mul_assoc, right_mul_factor]
    · have hiN' : i < N := by omega
      rw [ite_eq_right hi, zero_add, ih hiN', ← mul_assoc,
        factor_commutes_right, mul_assoc]

theorem rightVector_even (N : ℕ) (a : Fin N → R) (i : ℕ) :
    rightVector R N a (2 * i) = 0 := by
  simp only [rightVector, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  apply Finset.sum_eq_zero
  intro j hj
  have h : 2 * (j : ℕ) + 1 ≠ 2 * i := by omega
  simp only [Finsupp.single_apply, h, ite_false, if_false, mul_zero]

theorem coordinateDual_left_right (N : ℕ) (a b : Fin N → R) :
    Fock.coordinateDual R (leftVector R N a) (rightVector R N b) = 0 := by
  simp only [leftVector, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, Fock.coordinateDual_single, one_mul,
    rightVector_even, smul_zero, Finset.sum_const_zero]

theorem createVector_left (N : ℕ) (a : Fin N → R) :
    ExteriorAlgebra.ι R (leftVector R N a) = ∑ i, a i • left R i := by
  simp only [leftVector, map_sum, map_smul, left, Fock.generator]

theorem createVector_right (N : ℕ) (a : Fin N → R) :
    ExteriorAlgebra.ι R (rightVector R N a) = ∑ i, a i • right R i := by
  simp only [rightVector, map_sum, map_smul, right, Fock.generator]

theorem contractVector_left (N : ℕ) (a : Fin N → R) (x : Fock R) :
    Fock.contractVector R (leftVector R N a) x =
      ∑ i, a i • Fock.contract R (2 * (i : ℕ)) x := by
  let d : OneParticle R →ₗ[R] Fock R →ₗ[R] Fock R :=
    (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (OneParticle R)))).comp
      (Fock.coordinateDual R)
  change d (∑ i, a i • Finsupp.single (2 * (i : ℕ)) 1) x = _
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  apply Finset.sum_congr rfl
  intro i hi
  change a i • Fock.contractVector R (Finsupp.single (2 * (i : ℕ)) 1) x = _
  rw [Fock.contractVector_single]

theorem contractVector_kernel (N : ℕ) (a : Fin N → R) :
    Fock.contractVector R (leftVector R N a) (kernel R N) =
      ExteriorAlgebra.ι R (rightVector R N a) * kernel R N := by
  rw [contractVector_left, createVector_right, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [contract_kernel R N i i.isLt, smul_mul_assoc]

theorem normalList_create_of_orthogonal
    (L : List (OneParticle R × OneParticle R)) (y : OneParticle R) (x : Fock R)
    (h : ∀ a ∈ L, Fock.coordinateDual R a.2 y = 0) :
    Fock.normalList R L (Fock.createVector R y x) =
      (-1 : R) ^ L.length • Fock.createVector R y (Fock.normalList R L x) := by
  induction L generalizing x with
  | nil => simp
  | cons a L ih =>
    have ha : Fock.coordinateDual R a.2 y = 0 := h a (by simp)
    have hL : ∀ b ∈ L, Fock.coordinateDual R b.2 y = 0 :=
      fun b hb => h b (List.mem_cons_of_mem a hb)
    have hcc (z : Fock R) :
        Fock.createVector R a.1 (Fock.createVector R y z) =
          -Fock.createVector R y (Fock.createVector R a.1 z) :=
      eq_neg_iff_add_eq_zero.mpr (Fock.createVector_anticommute R a.1 y z)
    have hdc : Fock.contractVector R a.2 (Fock.createVector R y x) =
        -Fock.createVector R y (Fock.contractVector R a.2 x) := by
      rw [Fock.contractVector_createVector, ha, zero_smul, zero_sub]
    have hs : (-1 : R) ^ L.length * (-1 : R) ^ L.length = 1 := by
      rw [← mul_pow]
      simp
    simp only [Fock.normalList_cons, List.length_cons]
    rw [ih _ hL, hdc, map_neg, ih _ hL]
    simp only [map_smul, hcc, pow_succ, mul_neg, mul_one, neg_smul,
      smul_neg, smul_add, smul_smul, hs, one_smul, map_add]
    match_scalars <;>
      rcases neg_one_pow_eq_or R L.length with hsign | hsign <;>
      simp [hsign] <;> ring

theorem normalList_kernel (N : ℕ) (L : List ((Fin N → R) × (Fin N → R))) :
    Fock.normalList R (colouredList R N L) (kernel R N) =
      colouredProduct R N L * kernel R N := by
  induction L with
  | nil => simp [colouredList, colouredProduct]
  | cons a L ih =>
    have horth : ∀ b ∈ colouredList R N L,
        Fock.coordinateDual R b.2 (rightVector R N a.2) = 0 := by
      intro b hb
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
      exact coordinateDual_left_right R N c.2 a.2
    have hmove := normalList_create_of_orthogonal R (colouredList R N L)
      (rightVector R N a.2) (kernel R N) horth
    have hs : (-1 : R) ^ L.length * (-1 : R) ^ L.length = 1 := by
      rw [← mul_pow]
      simp
    simp only [colouredList, List.map_cons, Fock.normalList_cons, List.length_map]
    rw [contractVector_kernel]
    change ExteriorAlgebra.ι R (leftVector R N a.1) *
        Fock.normalList R (colouredList R N L) (kernel R N) +
      (-1 : R) ^ L.length • Fock.normalList R (colouredList R N L)
        (Fock.createVector R (rightVector R N a.2) (kernel R N)) = _
    rw [hmove]
    simp only [colouredList, List.length_map] at hs ⊢
    rw [smul_smul, hs, one_smul]
    simp only [Fock.createVector_apply]
    simp only [colouredList] at ih
    rw [← add_mul, ih]
    simp only [colouredProduct, List.map_cons, List.prod_cons, mul_assoc]

end Lemmata.FockCircuits.TwoColour
end
end

section
-- module Solutions.OAIQ684.FockCircuits_FiniteIdentity
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
attribute [-simp] _root_.Lemmata.FockCircuits.FiniteIdentity.finiteVector_apply _root_.Lemmata.FockCircuits.FiniteIdentity.kernel_smul _root_.Lemmata.FockCircuits.FiniteIdentity.leftInclusion_generator _root_.Lemmata.FockCircuits.FiniteIdentity.leftInclusion_ι _root_.Lemmata.FockCircuits.FiniteIdentity.leftParticle_single _root_.Lemmata.FockCircuits.FiniteIdentity.matrix_smul _root_.Lemmata.FockCircuits.FiniteIdentity.rightParticle_leftVector _root_.Lemmata.FockCircuits.FiniteIdentity.rightParticle_rightVector _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_kernel _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_left _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_right _root_.Lemmata.FockCircuits.Fock.augmentation_createVector _root_.Lemmata.FockCircuits.Fock.augmentation_ι _root_.Lemmata.FockCircuits.Fock.contractionLinear_apply _root_.Lemmata.FockCircuits.Fock.creationLinear_apply _root_.Lemmata.FockCircuits.Fock.normalPair_one _root_.Lemmata.FockCircuits.Matching.evaluate_cons _root_.Lemmata.FockCircuits.Matching.evaluate_nil _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

section

set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits.FiniteIdentity

theorem dualSign_mul_self (I : Finset ℕ) : dualSign I * dualSign I = 1 := by
  simp only [dualSign, ← mul_pow]
  simp

theorem contraction_reversal_sign (m n : ℕ) :
    Fock.contractionCoefficient n m * (-1 : ℤ) ^ (m + n + 1) =
      -Fock.contractionCoefficient m n := by
  have hc : (n + m).choose n = (m + n).choose m := by
    rw [Nat.choose_symm_add (a := n) (b := m), Nat.add_comm n m]
  have hs : (-1 : ℤ) ^ n * (-1 : ℤ) ^ n = 1 := by
    rw [← mul_pow]
    simp
  unfold Fock.contractionCoefficient
  rw [hc]
  simp only [pow_add, pow_one]
  calc
    _ = -(((-1 : ℤ) ^ n * (-1 : ℤ) ^ n) *
          ((-1 : ℤ) ^ m * ((m + n).choose m : ℤ))) := by ring
    _ = _ := by rw [hs]; ring

variable (R : Type*) [CommRing R]

theorem substitution_basis (L : ℕ) (I : Index L) :
    ExteriorAlgebra.map (substitution R L) (Fock.basis R I.val) =
      TwoColour.colouredProduct R L (sourceWord R L I) := by
  rw [Fock.basis_eq_sorted_prod, map_list_prod]
  unfold sourceWord TwoColour.colouredProduct
  rw [List.map_map, List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro m hm
  simp [Fock.generator, substitution_single]

theorem kernel_single (L : ℕ) (I : Index L) (c : R) :
    kernel R L (Pi.single I c) = c •
      Fock.normalList R (TwoColour.colouredList R L (sourceWord R L I))
        (TwoColour.kernel R L) := by
  rw [kernel, realize_single, map_smul, smul_mul_assoc, substitution_basis]
  rw [TwoColour.normalList_kernel]

theorem inversePrefix_eq_trunc (d M : ℕ) :
    inversePrefix R d M =
      PowerSeries.trunc M (PowerSeries.mk fun j => ((d + j).choose d : R)) := by
  ext n
  simp [inversePrefix_coeff, PowerSeries.coeff_trunc]

theorem inversePrefix_mul_coeff (d M n : ℕ) (hn : n < M) :
    (inversePrefix R d M * (1 - Polynomial.X) ^ (d + 1)).coeff n =
      if n = 0 then 1 else 0 := by
  let f : PowerSeries R := PowerSeries.mk fun j => ((d + j).choose d : R)
  have h := congrArg (fun p : Polynomial R => p.coeff n)
    (PowerSeries.trunc_trunc_mul (n := M) f ((1 - PowerSeries.X) ^ (d + 1)))
  simp only [PowerSeries.coeff_trunc, hn, ite_true, if_true] at h
  have hf : f * (1 - PowerSeries.X) ^ (d + 1) = 1 :=
    PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one R d
  rw [hf] at h
  rw [← Polynomial.coeff_coe]
  simpa only [f, inversePrefix_eq_trunc, Polynomial.coe_mul, Polynomial.coe_pow,
    Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X, PowerSeries.coeff_one] using h

theorem inversePrefix_boundary_dvd (d M : ℕ) :
    Polynomial.X ^ M ∣ inversePrefix R d M * (1 - Polynomial.X) ^ (d + 1) - 1 := by
  apply Polynomial.X_pow_dvd_iff.mpr
  intro n hn
  rw [Polynomial.coeff_sub, inversePrefix_mul_coeff R d M n hn, Polynomial.coeff_one]
  simp

theorem constantTerm_eq_zero_of_upperBound {p : LaurentPolynomial R} {a : ℤ}
    (hp : UpperBound R p a) (ha : a < 0) : p.coeff 0 = 0 := by
  by_contra h
  have := hp 0 (Finsupp.mem_support_iff.mpr h)
  omega

theorem constantTerm_eq_zero_of_lowerBound {p : LaurentPolynomial R} {a : ℤ}
    (hp : LowerBound R p a) (ha : 0 < a) : p.coeff 0 = 0 := by
  by_contra h
  have := hp 0 (Finsupp.mem_support_iff.mpr h)
  omega

theorem upperBound_mul {p q : LaurentPolynomial R} {a b : ℤ}
    (hp : UpperBound R p a) (hq : UpperBound R q b) :
    UpperBound R (p * q) (a + b) := by
  classical
  intro n hn
  by_contra h
  have hz : (p * q).coeff n = 0 := by
    rw [AddMonoidAlgebra.coeff_mul]
    unfold Finsupp.sum
    apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    have hi' := hp i hi
    have hj' := hq j hj
    have hij : i + j ≠ n := by omega
    simp [hij]
  exact (Finsupp.mem_support_iff.mp hn) hz

theorem lowerBound_mul {p q : LaurentPolynomial R} {a b : ℤ}
    (hp : LowerBound R p a) (hq : LowerBound R q b) :
    LowerBound R (p * q) (a + b) := by
  classical
  intro n hn
  by_contra h
  have hz : (p * q).coeff n = 0 := by
    rw [AddMonoidAlgebra.coeff_mul]
    unfold Finsupp.sum
    apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    have hi' := hp i hi
    have hj' := hq j hj
    have hij : i + j ≠ n := by omega
    simp [hij]
  exact (Finsupp.mem_support_iff.mp hn) hz

theorem upperBound_monomial (c : R) (n a : ℤ) (hn : n ≤ a) :
    UpperBound R (LaurentPolynomial.C c * LaurentPolynomial.T n) a := by
  intro i hi
  have hi' : i = n := Finset.mem_singleton.mp (LaurentPolynomial.support_C_mul_T c n hi)
  omega

theorem lowerBound_monomial (c : R) (n a : ℤ) (hn : a ≤ n) :
    LowerBound R (LaurentPolynomial.C c * LaurentPolynomial.T n) a := by
  intro i hi
  have hi' : i = n := Finset.mem_singleton.mp (LaurentPolynomial.support_C_mul_T c n hi)
  omega

theorem upperBound_sum {ι : Type*} (s : Finset ι) (f : ι → LaurentPolynomial R) (a : ℤ)
    (hf : ∀ i ∈ s, UpperBound R (f i) a) : UpperBound R (∑ i ∈ s, f i) a := by
  classical
  intro n hn
  by_contra h
  have hz : (∑ i ∈ s, f i).coeff n = 0 := by
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro i hi
    by_contra hni
    have := hf i hi n (Finsupp.mem_support_iff.mpr hni)
    omega
  exact (Finsupp.mem_support_iff.mp hn) hz

theorem lowerBound_sum {ι : Type*} (s : Finset ι) (f : ι → LaurentPolynomial R) (a : ℤ)
    (hf : ∀ i ∈ s, LowerBound R (f i) a) : LowerBound R (∑ i ∈ s, f i) a := by
  classical
  intro n hn
  by_contra h
  have hz : (∑ i ∈ s, f i).coeff n = 0 := by
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro i hi
    by_contra hni
    have := hf i hi n (Finsupp.mem_support_iff.mpr hni)
    omega
  exact (Finsupp.mem_support_iff.mp hn) hz

theorem forwardContraction_upperBound (L m n : ℕ) :
    UpperBound R (forwardTail R 0 L m n) (-2 * ((m : ℤ) + n + 1)) := by
  apply upperBound_sum
  intro k hk
  by_cases hnk : n ≤ k
  · apply upperBound_monomial
    omega
  · have hkn : k < n := by omega
    have hz : forwardMonomial R m n k = 0 := by
      simp [forwardMonomial, positiveCoefficient, Nat.choose_eq_zero_of_lt hkn]
    rw [hz]
    exact upperBound_zero R _

theorem reverseContraction_lowerBound (L m n : ℕ) :
    LowerBound R (reverseTail R 0 L m n) 0 := by
  apply lowerBound_sum
  intro k hk
  by_cases hmk : m ≤ k
  · apply lowerBound_monomial
    omega
  · have hkm : k < m := by omega
    have hz : reverseMonomial R m n k = 0 := by
      simp [reverseMonomial, positiveCoefficient, Nat.choose_eq_zero_of_lt hkm]
    rw [hz]
    exact lowerBound_zero R _

theorem sum_range_shift (f : ℕ → LaurentPolynomial R) (n L : ℕ) (hnL : n ≤ L)
    (hf : ∀ k < n, f k = 0) :
    (∑ k ∈ Finset.range L, f k) = ∑ j ∈ Finset.range (L - n), f (n + j) := by
  have hz : ∑ k ∈ Finset.range n, f k = 0 :=
    Finset.sum_eq_zero fun k hk => hf k (Finset.mem_range.mp hk)
  have hL : n + (L - n) = L := Nat.add_sub_of_le hnL
  calc
    _ = ∑ k ∈ Finset.range (n + (L - n)), f k := by rw [hL]
    _ = (∑ k ∈ Finset.range n, f k) +
        ∑ j ∈ Finset.range (L - n), f (n + j) := by rw [Finset.sum_range_add]
    _ = _ := by rw [hz, zero_add]

theorem forwardContraction_prefix (L m n : ℕ) (hnL : n ≤ L) :
    forwardTail R 0 L m n =
      LaurentPolynomial.C (Fock.contractionCoefficient m n : R) *
        LaurentPolynomial.T (-2 * ((m : ℤ) + n + 1)) *
          (inversePrefix R (m + n) (L - n)).eval₂
            LaurentPolynomial.C (LaurentPolynomial.T (-2)) := by
  classical
  simp only [forwardTail, Nat.Ico_zero_eq_range]
  rw [sum_range_shift R _ n L hnL (by
    intro k hk
    simp [forwardMonomial, positiveCoefficient, Nat.choose_eq_zero_of_lt hk])]
  simp only [inversePrefix, Polynomial.eval₂_finsetSum, Polynomial.eval₂_monomial,
    LaurentPolynomial.T_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hN : n + j + m = (m + n) + j := by omega
  have he : -2 * (((n + j : ℕ) : ℤ) + m + 1) =
      -2 * ((m : ℤ) + n + 1) + (j : ℤ) * (-2) := by push_cast <;> ring
  simp only [forwardMonomial, Fock.negative_mul_positive, hN, Int.cast_mul,
    Int.cast_natCast, map_mul]
  rw [he, LaurentPolynomial.T_add]
  ring

theorem reverseContraction_prefix (L m n : ℕ) (hmL : m ≤ L) :
    reverseTail R 0 L m n =
      LaurentPolynomial.C (Fock.contractionCoefficient n m : R) *
        (inversePrefix R (m + n) (L - m)).eval₂
          LaurentPolynomial.C (LaurentPolynomial.T 2) := by
  classical
  simp only [reverseTail, Nat.Ico_zero_eq_range]
  rw [sum_range_shift R _ m L hmL (by
    intro k hk
    simp [reverseMonomial, positiveCoefficient, Nat.choose_eq_zero_of_lt hk])]
  simp only [inversePrefix, Polynomial.eval₂_finsetSum, Polynomial.eval₂_monomial,
    LaurentPolynomial.T_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hN : m + j + n = (m + n) + j := by omega
  have hD : n + m = m + n := by omega
  have he : 2 * (((m + j : ℕ) : ℤ) - m) = (j : ℤ) * 2 := by push_cast <;> ring
  simp only [reverseMonomial, Fock.negative_mul_positive, hN, hD, Int.cast_mul,
    Int.cast_natCast, map_mul]
  rw [he]
  ring

theorem polynomial_eval_upperBound (p : Polynomial R) (a : ℤ) (ha : a ≤ 0) :
    UpperBound R (p.eval₂ LaurentPolynomial.C (LaurentPolynomial.T a)) 0 := by
  classical
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  apply upperBound_sum
  intro k hk
  rw [LaurentPolynomial.T_pow]
  apply upperBound_monomial
  exact mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg k) ha

theorem polynomial_eval_lowerBound (p : Polynomial R) (a : ℤ) (ha : 0 ≤ a) :
    LowerBound R (p.eval₂ LaurentPolynomial.C (LaurentPolynomial.T a)) 0 := by
  classical
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  apply lowerBound_sum
  intro k hk
  rw [LaurentPolynomial.T_pow]
  apply lowerBound_monomial
  exact mul_nonneg (Int.natCast_nonneg k) ha

theorem polynomial_eval_upperBound_of_dvd (p : Polynomial R) (M : ℕ)
    (hp : Polynomial.X ^ M ∣ p) (a : ℤ) (ha : a ≤ 0) :
    UpperBound R (p.eval₂ LaurentPolynomial.C (LaurentPolynomial.T a)) ((M : ℤ) * a) := by
  obtain ⟨q, rfl⟩ := hp
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    LaurentPolynomial.T_pow]
  have hT : UpperBound R (LaurentPolynomial.T ((M : ℤ) * a)) ((M : ℤ) * a) := by
    simpa using upperBound_monomial R 1 ((M : ℤ) * a) ((M : ℤ) * a) le_rfl
  simpa only [add_zero] using upperBound_mul R hT (polynomial_eval_upperBound R q a ha)

theorem polynomial_eval_lowerBound_of_dvd (p : Polynomial R) (M : ℕ)
    (hp : Polynomial.X ^ M ∣ p) (a : ℤ) (ha : 0 ≤ a) :
    LowerBound R (p.eval₂ LaurentPolynomial.C (LaurentPolynomial.T a)) ((M : ℤ) * a) := by
  obtain ⟨q, rfl⟩ := hp
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    LaurentPolynomial.T_pow]
  have hT : LowerBound R (LaurentPolynomial.T ((M : ℤ) * a)) ((M : ℤ) * a) := by
    simpa using lowerBound_monomial R 1 ((M : ℤ) * a) ((M : ℤ) * a) le_rfl
  simpa only [add_zero] using lowerBound_mul R hT (polynomial_eval_lowerBound R q a ha)

theorem inversePrefix_cleared_upperBound (d M : ℕ) :
    UpperBound R
      ((inversePrefix R d M).eval₂ LaurentPolynomial.C (LaurentPolynomial.T (-2)) *
        (1 - LaurentPolynomial.T (-2)) ^ (d + 1) - 1) (-2 * (M : ℤ)) := by
  simpa [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, mul_comm] using
    polynomial_eval_upperBound_of_dvd R _ M (inversePrefix_boundary_dvd R d M) (-2) (by omega)

theorem inversePrefix_cleared_lowerBound (d M : ℕ) :
    LowerBound R
      ((inversePrefix R d M).eval₂ LaurentPolynomial.C (LaurentPolynomial.T 2) *
        (1 - LaurentPolynomial.T 2) ^ (d + 1) - 1) (2 * (M : ℤ)) := by
  simpa [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, mul_comm] using
    polynomial_eval_lowerBound_of_dvd R _ M (inversePrefix_boundary_dvd R d M) 2 (by omega)

theorem forwardContraction_cleared (L m n : ℕ) (hnL : n ≤ L) :
    UpperBound R
      ((LaurentPolynomial.T 2 - 1) ^ (m + n + 1) * forwardTail R 0 L m n -
        LaurentPolynomial.C (Fock.contractionCoefficient m n : R))
      (-2 * ((L - n : ℕ) : ℤ)) := by
  rw [forwardContraction_prefix R L m n hnL]
  let γ : LaurentPolynomial R := LaurentPolynomial.C (Fock.contractionCoefficient m n : R)
  let P := (inversePrefix R (m + n) (L - n)).eval₂
    LaurentPolynomial.C (LaurentPolynomial.T (-2))
  have hs : (LaurentPolynomial.T 2 - 1) *
      (LaurentPolynomial.T (-2) : LaurentPolynomial R) =
        1 - LaurentPolynomial.T (-2) := by
    rw [sub_mul, ← LaurentPolynomial.T_add]
    norm_num
  have hT : (LaurentPolynomial.T (-2 * ((m : ℤ) + n + 1)) : LaurentPolynomial R) =
      LaurentPolynomial.T (-2) ^ (m + n + 1) := by
    rw [LaurentPolynomial.T_pow]
    congr 1
    push_cast
    ring
  have hp : (LaurentPolynomial.T 2 - 1) ^ (m + n + 1) *
      (LaurentPolynomial.T (-2 * ((m : ℤ) + n + 1)) : LaurentPolynomial R) =
        (1 - LaurentPolynomial.T (-2)) ^ (m + n + 1) := by
    rw [hT, ← mul_pow, hs]
  have he : (LaurentPolynomial.T 2 - 1) ^ (m + n + 1) *
        (γ * LaurentPolynomial.T (-2 * ((m : ℤ) + n + 1)) * P) - γ =
      γ * (P * (1 - LaurentPolynomial.T (-2)) ^ (m + n + 1) - 1) := by
    calc
      _ = γ * (((LaurentPolynomial.T 2 - 1) ^ (m + n + 1) *
          LaurentPolynomial.T (-2 * ((m : ℤ) + n + 1))) * P - 1) := by ring
      _ = _ := by rw [hp]; ring
  rw [he]
  have hγ : UpperBound R γ 0 := by
    simpa [γ] using upperBound_monomial R (Fock.contractionCoefficient m n : R) 0 0 le_rfl
  simpa only [zero_add] using
    upperBound_mul R hγ (inversePrefix_cleared_upperBound R (m + n) (L - n))

theorem reverseContraction_cleared (L m n : ℕ) (hmL : m ≤ L) :
    LowerBound R
      ((LaurentPolynomial.T 2 - 1) ^ (m + n + 1) * reverseTail R 0 L m n +
        LaurentPolynomial.C (Fock.contractionCoefficient m n : R))
      (2 * ((L - m : ℕ) : ℤ)) := by
  rw [reverseContraction_prefix R L m n hmL]
  let γ : LaurentPolynomial R := LaurentPolynomial.C (Fock.contractionCoefficient n m : R)
  let P := (inversePrefix R (m + n) (L - m)).eval₂
    LaurentPolynomial.C (LaurentPolynomial.T 2)
  have hsign : γ * (-1 : LaurentPolynomial R) ^ (m + n + 1) =
      -LaurentPolynomial.C (Fock.contractionCoefficient m n : R) := by
    simpa only [γ, map_intCast, Int.coe_castRingHom, Int.cast_mul, Int.cast_pow,
      Int.cast_neg, Int.cast_one] using
      congrArg (Int.castRingHom (LaurentPolynomial R)) (contraction_reversal_sign m n)
  have hγ : LowerBound R (γ * (-1 : LaurentPolynomial R) ^ (m + n + 1)) 0 := by
    rw [hsign]
    simpa using lowerBound_monomial R (-(Fock.contractionCoefficient m n : R)) 0 0 le_rfl
  have hs : (LaurentPolynomial.T 2 - 1 : LaurentPolynomial R) =
      (-1) * (1 - LaurentPolynomial.T 2) := by ring
  have hΓ : (LaurentPolynomial.C (Fock.contractionCoefficient m n : R) : LaurentPolynomial R) =
      -(γ * (-1) ^ (m + n + 1)) := by rw [hsign]; simp
  have he : (LaurentPolynomial.T 2 - 1) ^ (m + n + 1) * (γ * P) +
        LaurentPolynomial.C (Fock.contractionCoefficient m n : R) =
      (γ * (-1) ^ (m + n + 1)) * (P * (1 - LaurentPolynomial.T 2) ^ (m + n + 1) - 1) := by
    rw [hΓ, hs, mul_pow]
    ring
  rw [he]
  simpa only [zero_add] using
    lowerBound_mul R hγ (inversePrefix_cleared_lowerBound R (m + n) (L - m))

end Lemmata.FockCircuits.FiniteIdentity
end
end

section
-- module Solutions.OAIQ684.FockCircuits_KernelCoevaluation
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
attribute [-simp] _root_.Lemmata.FockCircuits.FiniteIdentity.finiteVector_apply _root_.Lemmata.FockCircuits.FiniteIdentity.kernel_smul _root_.Lemmata.FockCircuits.FiniteIdentity.leftInclusion_ι _root_.Lemmata.FockCircuits.FiniteIdentity.leftParticle_single _root_.Lemmata.FockCircuits.FiniteIdentity.rightParticle_leftVector _root_.Lemmata.FockCircuits.FiniteIdentity.rightParticle_rightVector _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_kernel _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_left _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_right _root_.Lemmata.FockCircuits.Fock.augmentation_createVector _root_.Lemmata.FockCircuits.Fock.augmentation_ι _root_.Lemmata.FockCircuits.Fock.contractionLinear_apply _root_.Lemmata.FockCircuits.Fock.creationLinear_apply _root_.Lemmata.FockCircuits.Fock.normalPair_one _root_.Lemmata.FockCircuits.Matching.evaluate_cons _root_.Lemmata.FockCircuits.Matching.evaluate_nil _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators

namespace Lemmata.FockCircuits.FiniteIdentity

theorem sortedLT_append_mpr_q {D : Type*} [LinearOrder D] {l₁ l₂ : List D}
    (h : l₁.SortedLT ∧ l₂.SortedLT ∧ ∀ a ∈ l₁, ∀ b ∈ l₂, a < b) : (l₁ ++ l₂).SortedLT :=
  List.sortedLT_iff_pairwise.mpr (List.pairwise_append.mpr
    ⟨List.sortedLT_iff_pairwise.mp h.1, List.sortedLT_iff_pairwise.mp h.2.1, h.2.2⟩)

variable (R : Type*) [CommRing R]

theorem exteriorBasis_mul_ordered {M D : Type*} [AddCommGroup M] [Module R M]
    [LinearOrder D] (b : Module.Basis D R M) (I J : Finset D)
    (hIJ : ∀ i ∈ I, ∀ j ∈ J, i < j) :
    b.ExteriorAlgebra I * b.ExteriorAlgebra J = b.ExteriorAlgebra (I ∪ J) := by
  have hsort : (I ∪ J).sort = I.sort ++ J.sort := by
    apply (Finset.sortedLT_sort _).eq_of_mem_iff
    · exact sortedLT_append_mpr_q ⟨I.sortedLT_sort, J.sortedLT_sort,
        by simpa only [Finset.mem_sort] using hIJ⟩
    · intro d
      simp
  rw [Fock.exteriorBasis_eq_sorted_prod R b,
    Fock.exteriorBasis_eq_sorted_prod R b,
    Fock.exteriorBasis_eq_sorted_prod R b, hsort, List.map_append, List.prod_append]

@[simp] theorem colourBasis_empty : colourBasis R ∅ = 1 := by
  exact (Fock.exteriorBasis_eq_sorted_prod R _ ∅).trans (by simp)

theorem colourBasis_split (I J : Finset ℕ) :
    colourBasis R (colourIndex I ∅) * colourBasis R (colourIndex ∅ J) =
      colourBasis R (colourIndex I J) := by
  unfold colourBasis
  have hIJ : ∀ i ∈ colourIndex I ∅, ∀ j ∈ colourIndex ∅ J, i < j := by
    intro i hi j hj
    simp only [colourIndex, Finset.image_empty, Finset.union_empty,
      Finset.empty_union] at hi hj
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hj
    exact Sum.Lex.sep a b
  simpa only [colourIndex, Finset.image_empty, Finset.union_empty,
    Finset.empty_union] using exteriorBasis_mul_ordered R
      ((Finsupp.basisSingleOne : Module.Basis ℕ R (OneParticle R)).reindex
        (Equiv.natSumNatEquivNat.symm.trans toLex))
      (colourIndex I ∅) (colourIndex ∅ J) hIJ

theorem sort_image_strictMono {D E : Type*} [LinearOrder D] [LinearOrder E]
    (f : D → E) (hf : StrictMono f) (I : Finset D) :
    (I.image f).sort = I.sort.map f := by
  apply (I.image f).sortedLT_sort.eq_of_mem_iff
    (hf.sortedLT_listMap.mpr I.sortedLT_sort)
  intro d
  simp

theorem colourBasis_left_word (I : Finset ℕ) :
    colourBasis R (colourIndex I ∅) = (I.sort.map (TwoColour.left R)).prod := by
  unfold colourBasis
  rw [Fock.exteriorBasis_eq_sorted_prod]
  simp only [colourIndex, Finset.image_empty, Finset.union_empty]
  rw [sort_image_strictMono (fun i : ℕ => toLex (Sum.inl i : ℕ ⊕ ℕ))
    (fun _ _ h => Sum.Lex.inl h) I]
  simp [List.map_map, Function.comp_def, Module.Basis.reindex_apply,
    Finsupp.coe_basisSingleOne, Equiv.natSumNatEquivNat_apply,
    TwoColour.left, Fock.generator]
  rfl

theorem colourBasis_right_word (I : Finset ℕ) :
    colourBasis R (colourIndex ∅ I) = (I.sort.map (TwoColour.right R)).prod := by
  unfold colourBasis
  rw [Fock.exteriorBasis_eq_sorted_prod]
  simp only [colourIndex, Finset.image_empty, Finset.empty_union]
  rw [sort_image_strictMono (fun i : ℕ => toLex (Sum.inr i : ℕ ⊕ ℕ))
    (fun _ _ h => Sum.Lex.inr h) I]
  simp [List.map_map, Function.comp_def, Module.Basis.reindex_apply,
    Finsupp.coe_basisSingleOne, Equiv.natSumNatEquivNat_apply,
    TwoColour.right, Fock.generator]
  rfl

theorem leftInclusion_basis (I : Finset ℕ) :
    leftInclusion R (Fock.basis R I) = colourBasis R (colourIndex I ∅) := by
  rw [Fock.basis_eq_sorted_prod, map_list_prod, colourBasis_left_word,
    List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro i hi
  exact leftInclusion_generator R i

theorem colourIndex_eq_iff (I J K L : Finset ℕ) :
    colourIndex I J = colourIndex K L ↔ I = K ∧ J = L := by
  constructor
  · intro h
    constructor
    · apply Finset.ext
      intro i
      calc
        i ∈ I ↔ toLex (Sum.inl i : ℕ ⊕ ℕ) ∈ colourIndex I J := by simp [colourIndex]
        _ ↔ toLex (Sum.inl i : ℕ ⊕ ℕ) ∈ colourIndex K L := by rw [h]
        _ ↔ i ∈ K := by simp [colourIndex]
    · apply Finset.ext
      intro i
      calc
        i ∈ J ↔ toLex (Sum.inr i : ℕ ⊕ ℕ) ∈ colourIndex I J := by simp [colourIndex]
        _ ↔ toLex (Sum.inr i : ℕ ⊕ ℕ) ∈ colourIndex K L := by rw [h]
        _ ↔ i ∈ L := by simp [colourIndex]
  · rintro ⟨rfl, rfl⟩
    rfl

theorem leftInclusion_right_coefficient (x : Fock R) (I J K : Finset ℕ) :
    (colourBasis R).repr
        (leftInclusion R x * colourBasis R (colourIndex ∅ J)) (colourIndex I K) =
      if J = K then (Fock.basis R).repr x I else 0 := by
  classical
  let F : Fock R →ₗ[R] R :=
    ((Finsupp.lapply (colourIndex I K)).comp (colourBasis R).repr.toLinearMap).comp
      ((LinearMap.mulRight R (colourBasis R (colourIndex ∅ J))).comp
        (leftInclusion R).toLinearMap)
  let G : Fock R →ₗ[R] R :=
    if J = K then (Finsupp.lapply I).comp (Fock.basis R).repr.toLinearMap else 0
  have h : F = G := by
    apply (Fock.basis R).ext
    intro A
    by_cases hJK : J = K <;>
      simp [F, G, hJK, leftInclusion_basis, colourBasis_split, colourIndex_eq_iff,
        Finsupp.single_apply]
  by_cases hJK : J = K <;> simpa [F, G, hJK] using LinearMap.congr_fun h x

theorem right_word_move (j : ℕ) (I : List ℕ) :
    TwoColour.right R j * (I.map (TwoColour.left R)).prod =
      (-1 : R) ^ I.length •
        ((I.map (TwoColour.left R)).prod * TwoColour.right R j) := by
  induction I with
  | nil => simp
  | cons i I ih =>
    have hc : TwoColour.right R j * TwoColour.left R i =
        -(TwoColour.left R i * TwoColour.right R j) := by
      apply eq_neg_iff_add_eq_zero.mpr
      exact Fock.generator_anticommute R _ _
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    rw [← mul_assoc, hc]
    simp only [neg_mul, mul_assoc, ih, mul_smul_comm, ← smul_neg,
      pow_succ, mul_neg, mul_one, neg_smul]

theorem paired_word_ordering (I : List ℕ) :
    (I.map fun i => TwoColour.left R i * TwoColour.right R i).prod =
      (-1 : R) ^ (I.length.choose 2) •
        ((I.map (TwoColour.left R)).prod * (I.map (TwoColour.right R)).prod) := by
  induction I with
  | nil => simp
  | cons i I ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    rw [ih]
    calc
      _ = (-1 : R) ^ (I.length.choose 2) •
          (TwoColour.left R i *
            ((TwoColour.right R i * (I.map (TwoColour.left R)).prod) *
              (I.map (TwoColour.right R)).prod)) := by
        simp only [mul_smul_comm, mul_assoc]
      _ = (-1 : R) ^ (I.length.choose 2) •
          ((-1 : R) ^ I.length •
            ((TwoColour.left R i * (I.map (TwoColour.left R)).prod) *
              (TwoColour.right R i * (I.map (TwoColour.right R)).prod))) := by
        rw [right_word_move]
        simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]
      _ = _ := by
        rw [smul_smul, ← pow_add]
        congr 2
        simp [Nat.choose_succ_succ, Nat.add_comm]

theorem paired_word_basis (I : Finset ℕ) :
    (I.sort.map fun i => TwoColour.left R i * TwoColour.right R i).prod =
      (dualSign I : R) • colourBasis R (colourIndex I I) := by
  rw [paired_word_ordering, ← colourBasis_left_word, ← colourBasis_right_word,
    colourBasis_split]
  congr 1
  simp [dualSign, Nat.choose_two_right]

theorem pairedWord_insert_max {I : Finset ℕ} {j : ℕ}
    (hI : ∀ i ∈ I, i < j) :
    pairedWord R (insert j I) =
      pairedWord R I * (TwoColour.left R j * TwoColour.right R j) := by
  have hsort : (insert j I).sort = I.sort ++ [j] := by
    apply (insert j I).sortedLT_sort.eq_of_mem_iff
    · exact sortedLT_append_mpr_q ⟨I.sortedLT_sort, by simp [List.sortedLT_iff_pairwise],
        by simpa using hI⟩
    · intro i
      simp [or_comm]
  simp only [pairedWord, hsort, List.map_append, List.map_singleton,
    List.prod_append, List.prod_singleton]

theorem pair_commutes_pairedWord (j : ℕ) (I : Finset ℕ) :
    (TwoColour.left R j * TwoColour.right R j) * pairedWord R I =
      pairedWord R I * (TwoColour.left R j * TwoColour.right R j) := by
  have h : Commute (TwoColour.factor R j) (pairedWord R I) := by
    apply Commute.list_prod_right
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact (show Commute (TwoColour.factor R j) (TwoColour.left R i) from
      TwoColour.factor_commutes_generator R j (2 * i)).mul_right
        (show Commute (TwoColour.factor R j) (TwoColour.right R i) from
          TwoColour.factor_commutes_generator R j (2 * i + 1))
  have he : pairedWord R I +
      (TwoColour.left R j * TwoColour.right R j) * pairedWord R I =
      pairedWord R I + pairedWord R I * (TwoColour.left R j * TwoColour.right R j) := by
    simpa only [TwoColour.factor, add_mul, one_mul, mul_add, mul_one] using h.eq
  exact add_left_cancel he

theorem kernel_pairedWord (L : ℕ) :
    TwoColour.kernel R L = ∑ I ∈ (Finset.range L).powerset, pairedWord R I := by
  induction L with
  | zero => simp [pairedWord]
  | succ L ih =>
    rw [TwoColour.kernel_succ, ih, Finset.mul_sum, Finset.range_add_one,
      Finset.sum_powerset_insert (by simp), ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro I hI
    have hIL : ∀ i ∈ I, i < L := fun i hi =>
      Finset.mem_range.mp (Finset.mem_powerset.mp hI hi)
    rw [pairedWord_insert_max R hIL]
    simp only [TwoColour.factor, add_mul, one_mul, pair_commutes_pairedWord]

theorem kernel_coevaluation (L : ℕ) :
    TwoColour.kernel R L = ∑ I ∈ (Finset.range L).powerset,
      (dualSign I : R) • colourBasis R (colourIndex I I) := by
  rw [kernel_pairedWord]
  apply Finset.sum_congr rfl
  intro I hI
  exact paired_word_basis R I

theorem kernel_diagonal_coefficient (L : ℕ) (I J : Finset ℕ) :
    (colourBasis R).repr (TwoColour.kernel R L) (colourIndex I J) =
      if I = J ∧ I ⊆ Finset.range L then (dualSign I : R) else 0 := by
  rw [kernel_coevaluation]
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    smul_eq_mul, Module.Basis.repr_self_apply, colourIndex_eq_iff]
  by_cases hIJ : I = J
  · subst J
    simp [Finset.mem_powerset]
  · have hz (K : Finset ℕ) : ¬(K = I ∧ K = J) := by
      rintro ⟨rfl, rfl⟩
      exact hIJ rfl
    simp [hIJ, hz]

end Lemmata.FockCircuits.FiniteIdentity
end
end

section
-- module Solutions.OAIQ684.FockCircuits_KernelOperators
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
attribute [-simp] _root_.Lemmata.FockCircuits.FiniteIdentity.rightParticle_leftVector _root_.Lemmata.FockCircuits.FiniteIdentity.rightParticle_rightVector _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_kernel _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_left _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_right _root_.Lemmata.FockCircuits.Fock.augmentation_createVector _root_.Lemmata.FockCircuits.Fock.augmentation_ι _root_.Lemmata.FockCircuits.Fock.contractionLinear_apply _root_.Lemmata.FockCircuits.Fock.creationLinear_apply _root_.Lemmata.FockCircuits.Fock.normalPair_one _root_.Lemmata.FockCircuits.Matching.evaluate_cons _root_.Lemmata.FockCircuits.Matching.evaluate_nil _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators

namespace Lemmata.FockCircuits.FiniteIdentity

variable (R : Type*) [CommRing R]

theorem leftParticle_even (v : OneParticle R) (i : ℕ) :
    leftParticle R v (2 * i) = v i := by
  have h : (Finsupp.lapply (2 * i)).comp (leftParticle R) = Finsupp.lapply i := by
    apply (Finsupp.basisSingleOne : Module.Basis ℕ R (OneParticle R)).ext
    intro j
    by_cases hji : j = i
    · subst j
      simp [Finsupp.lapply_apply]
    · have hne : 2 * j ≠ 2 * i := by omega
      simp [Finsupp.lapply_apply, Finsupp.single_apply, hji, hne]
  exact LinearMap.congr_fun h v

theorem contract_right_word (i : ℕ) (J : List ℕ) :
    Fock.contract R (2 * i) (J.map (TwoColour.right R)).prod = 0 := by
  induction J with
  | nil => simp
  | cons j J ih =>
    simp only [List.map_cons, List.prod_cons, TwoColour.contract_left_right,
      ih, mul_zero, neg_zero]

theorem contract_leftInclusion_mul_right (i : ℕ) (x : Fock R) (J : Finset ℕ) :
    Fock.contract R (2 * i) (leftInclusion R x * colourBasis R (colourIndex ∅ J)) =
      leftInclusion R (Fock.contract R i x) * colourBasis R (colourIndex ∅ J) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [AlgHom.commutes, ← Algebra.smul_def, map_smul, colourBasis_right_word,
      contract_right_word]
    simp [Fock.contract, CliffordAlgebra.contractLeft_algebraMap]
  | add x y hx hy =>
    simp only [map_add, add_mul, hx, hy]
  | ι_mul x v ih =>
    have hm (y z : Fock R) : leftInclusion R (y * z) =
        leftInclusion R y * leftInclusion R z := (leftInclusion R).map_mul y z
    have hι : leftInclusion R (ExteriorAlgebra.ι R v) =
        ExteriorAlgebra.ι R (leftParticle R v) :=
      ExteriorAlgebra.map_apply_ι _ _
    have hd (w : OneParticle R) (k : ℕ) (z : Fock R) :
        Fock.contract R k (ExteriorAlgebra.ι R w * z) =
          w k • z - ExteriorAlgebra.ι R w * Fock.contract R k z := by
      simpa only [Fock.contract, Finsupp.lapply_apply] using
        (CliffordAlgebra.contractLeft_ι_mul
          (Q := (0 : QuadraticForm R (OneParticle R))) (Finsupp.lapply k) w z)
    rw [hm, hι, mul_assoc, hd, leftParticle_even, ih, hd,
      map_sub, map_smul, hm, hι]
    simp only [smul_mul_assoc, sub_mul, mul_assoc]

theorem coordinateDual_finiteVector (L : ℕ) (a b : Fin L → R) :
    Fock.coordinateDual R (finiteVector R L a) (finiteVector R L b) =
      ∑ i, a i * b i := by
  change Fock.coordinateDual R (∑ i : Fin L, a i • Finsupp.single (i : ℕ) (1 : R))
    (finiteVector R L b) = _
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Fock.coordinateDual_single, one_mul, finiteVector_apply, smul_eq_mul]

theorem leftParticle_finiteVector (L : ℕ) (a : Fin L → R) :
    leftParticle R (finiteVector R L a) = TwoColour.leftVector R L a := by
  simp [finiteVector, TwoColour.leftVector, smul_smul]

theorem contractVector_finiteVector (L : ℕ) (a : Fin L → R) (x : Fock R) :
    Fock.contractVector R (finiteVector R L a) x =
      ∑ i, a i • Fock.contract R i x := by
  let d : OneParticle R →ₗ[R] Fock R →ₗ[R] Fock R :=
    (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (OneParticle R)))).comp
      (Fock.coordinateDual R)
  change d (∑ i : Fin L, a i • Finsupp.single (i : ℕ) (1 : R)) x = _
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  apply Finset.sum_congr rfl
  intro i hi
  change a i • Fock.contractVector R (Finsupp.single (i : ℕ) (1 : R)) x = _
  rw [Fock.contractVector_single]

theorem createVector_leftInclusion_mul_right (L : ℕ) (a : Fin L → R)
    (x : Fock R) (J : Finset ℕ) :
    Fock.createVector R (TwoColour.leftVector R L a)
        (leftInclusion R x * colourBasis R (colourIndex ∅ J)) =
      leftInclusion R (Fock.createVector R (finiteVector R L a) x) *
        colourBasis R (colourIndex ∅ J) := by
  simp only [Fock.createVector_apply, map_mul, leftInclusion_ι,
    leftParticle_finiteVector, mul_assoc]

theorem contractVector_leftInclusion_mul_right (L : ℕ) (a : Fin L → R)
    (x : Fock R) (J : Finset ℕ) :
    Fock.contractVector R (TwoColour.leftVector R L a)
        (leftInclusion R x * colourBasis R (colourIndex ∅ J)) =
      leftInclusion R (Fock.contractVector R (finiteVector R L a) x) *
        colourBasis R (colourIndex ∅ J) := by
  rw [TwoColour.contractVector_left, contractVector_finiteVector]
  simp only [map_sum, map_smul, Finset.sum_mul, smul_mul_assoc,
    contract_leftInclusion_mul_right]

theorem normalList_leftInclusion_mul_right (L : ℕ)
    (S : List ((Fin L → R) × (Fin L → R))) (x : Fock R) (J : Finset ℕ) :
    Fock.normalList R (TwoColour.colouredList R L S)
        (leftInclusion R x * colourBasis R (colourIndex ∅ J)) =
      leftInclusion R (Fock.normalList R (plainList R L S) x) *
        colourBasis R (colourIndex ∅ J) := by
  induction S generalizing x with
  | nil => simp [TwoColour.colouredList, plainList]
  | cons a S ih =>
    simp only [TwoColour.colouredList, plainList, List.map_cons,
      Fock.normalList_cons, List.length_map]
    change Fock.createVector R (TwoColour.leftVector R L a.1)
        (Fock.normalList R (TwoColour.colouredList R L S)
          (leftInclusion R x * colourBasis R (colourIndex ∅ J))) +
        (-1 : R) ^ S.length • Fock.normalList R (TwoColour.colouredList R L S)
          (Fock.contractVector R (TwoColour.leftVector R L a.2)
            (leftInclusion R x * colourBasis R (colourIndex ∅ J))) = _
    rw [ih, createVector_leftInclusion_mul_right,
      contractVector_leftInclusion_mul_right, ih]
    simp only [map_add, map_smul, add_mul, smul_mul_assoc, plainList]

theorem normalList_kernel_coevaluation (L : ℕ)
    (S : List ((Fin L → R) × (Fin L → R))) :
    Fock.normalList R (TwoColour.colouredList R L S) (TwoColour.kernel R L) =
      ∑ J ∈ (Finset.range L).powerset, (dualSign J : R) •
        (leftInclusion R (Fock.normalList R (plainList R L S) (Fock.basis R J)) *
          colourBasis R (colourIndex ∅ J)) := by
  rw [kernel_coevaluation]
  simp only [map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro J hJ
  congr 1
  rw [← colourBasis_split, ← leftInclusion_basis, normalList_leftInclusion_mul_right]

theorem normalList_kernel_coefficient (L : ℕ)
    (S : List ((Fin L → R) × (Fin L → R))) (I J : Index L) :
    (colourBasis R).repr
        (Fock.normalList R (TwoColour.colouredList R L S) (TwoColour.kernel R L))
        (colourIndex I.val J.val) =
      (dualSign J.val : R) *
        (Fock.basis R).repr (Fock.normalList R (plainList R L S) (Fock.basis R J.val)) I.val := by
  rw [normalList_kernel_coevaluation]
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    smul_eq_mul, leftInclusion_right_coefficient]
  simp [Finset.mem_powerset.mp J.property]

theorem matrix_single_eq_normalList (L : ℕ) (A I J : Index L) (c : R) :
    matrix R L (Pi.single A c) I J = c *
      (Fock.basis R).repr
        (Fock.normalList R (plainList R L (sourceWord R L A)) (Fock.basis R J.val)) I.val := by
  rw [matrix, kernel_single, map_smul, Finsupp.smul_apply, smul_eq_mul,
    normalList_kernel_coefficient]
  have hs : (dualSign J.val : R) * (dualSign J.val : R) = 1 := by
    have h := congrArg (fun z : ℤ => (z : R)) (dualSign_mul_self J.val)
    simpa only [Int.cast_mul, Int.cast_one] using h
  calc
    _ = c * ((dualSign J.val : R) * (dualSign J.val : R)) *
        (Fock.basis R).repr
          (Fock.normalList R (plainList R L (sourceWord R L A)) (Fock.basis R J.val)) I.val := by ring
    _ = _ := by rw [hs, mul_one]

end Lemmata.FockCircuits.FiniteIdentity
end
end

section
-- module Solutions.OAIQ684.FockCircuits_KernelRectangle
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

section

set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits.KernelRectangle

noncomputable section

variable {R D E M X : Type*} [CommRing R] [Fintype D]
  [AddCommGroup M] [Module R M]

theorem coefficientMatrix_comp_projection (b : Module.Basis E R M) (index : D → E)
    (S T : M →ₗ[R] M) (i j : D) :
    coefficientMatrix b index (T.comp ((projection b index).comp S)) i j =
      ∑ k, coefficientMatrix b index S k j * coefficientMatrix b index T i k := by
  simp only [coefficientMatrix, LinearMap.comp_apply, projection_apply, map_sum, map_smul,
    Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]

end

end Lemmata.FockCircuits.KernelRectangle
end
end

section
-- module Solutions.OAIQ684.FockCircuits_OperatorMatrix
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Lemmata.FockCircuits.FiniteIdentity

open scoped BigOperators

noncomputable section

variable (R : Type*) [CommRing R]

theorem finiteProjection_basis {L : ℕ} (I : Finset ℕ) (hI : I ⊆ Finset.range L) :
    finiteProjection R L (Fock.basis R I) = Fock.basis R I :=
  KernelRectangle.projection_basis (Fock.basis R) (fun I : Index L => I.val)
    Subtype.val_injective ⟨I, Finset.mem_powerset.mpr hI⟩

theorem finiteProjection_create_basis {L i : ℕ} (hi : i < L) (I : Index L) :
    finiteProjection R L (Fock.create R i (Fock.basis R I.val)) =
      Fock.create R i (Fock.basis R I.val) := by
  by_cases hmem : i ∈ I.val
  · simp only [Fock.create_basis_of_mem R hmem, map_zero]
  · obtain ⟨ε, hε⟩ := Fock.create_basis_of_not_mem R hmem
    rw [hε, Units.smul_def, map_zsmul]
    rw [finiteProjection_basis R (insert i I.val)
      (Finset.insert_subset (Finset.mem_range.mpr hi) (Finset.mem_powerset.mp I.property))]

theorem finiteProjection_contract_basis {L : ℕ} (i : ℕ) (I : Index L) :
    finiteProjection R L (Fock.contract R i (Fock.basis R I.val)) =
      Fock.contract R i (Fock.basis R I.val) := by
  by_cases hmem : i ∈ I.val
  · obtain ⟨ε, hε⟩ := Fock.contract_basis_of_mem R hmem
    rw [hε, Units.smul_def, map_zsmul]
    rw [finiteProjection_basis R (I.val.erase i)
      ((Finset.erase_subset i I.val).trans (Finset.mem_powerset.mp I.property))]
  · simp only [Fock.contract_basis_of_not_mem R hmem, map_zero]

theorem finiteProjection_operator {L : ℕ} (T : Fock R →ₗ[R] Fock R)
    (hT : ∀ I : Index L,
      finiteProjection R L (T (Fock.basis R I.val)) = T (Fock.basis R I.val))
    (v : Fock R) (hv : finiteProjection R L v = v) :
    finiteProjection R L (T v) = T v := by
  have hh := congrArg T hv
  calc
    finiteProjection R L (T v) = finiteProjection R L (T (finiteProjection R L v)) :=
      congrArg (finiteProjection R L) hh.symm
    _ = T (finiteProjection R L v) := by
      change finiteProjection R L (T (∑ I : Index L,
        (Fock.basis R).repr v I.val • Fock.basis R I.val)) =
        T (∑ I : Index L, (Fock.basis R).repr v I.val • Fock.basis R I.val)
      simp only [map_sum, map_smul]
      apply Finset.sum_congr rfl
      intro I hI
      rw [hT I]
    _ = T v := hh

theorem finiteProjection_create {L i : ℕ} (hi : i < L) (v : Fock R)
    (hv : finiteProjection R L v = v) :
    finiteProjection R L (Fock.create R i v) = Fock.create R i v :=
  finiteProjection_operator R (Fock.create R i) (finiteProjection_create_basis R hi) v hv

theorem finiteProjection_contract {L : ℕ} (i : ℕ) (v : Fock R)
    (hv : finiteProjection R L v = v) :
    finiteProjection R L (Fock.contract R i v) = Fock.contract R i v :=
  finiteProjection_operator R (Fock.contract R i) (finiteProjection_contract_basis R i) v hv

theorem createVector_finiteVector (L : ℕ) (a : Fin L → R) (v : Fock R) :
    Fock.createVector R (finiteVector R L a) v = ∑ i, a i • Fock.create R i v := by
  simp only [Fock.createVector_apply, finiteVector, map_sum, map_smul,
    Finset.sum_mul, smul_mul_assoc, Fock.create_apply, Fock.generator]

theorem finiteProjection_createVector {L : ℕ} (a : Fin L → R) (v : Fock R)
    (hv : finiteProjection R L v = v) :
    finiteProjection R L (Fock.createVector R (finiteVector R L a) v) =
      Fock.createVector R (finiteVector R L a) v := by
  simp only [createVector_finiteVector, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [finiteProjection_create R i.isLt v hv]

theorem finiteProjection_contractVector {L : ℕ} (a : Fin L → R) (v : Fock R)
    (hv : finiteProjection R L v = v) :
    finiteProjection R L (Fock.contractVector R (finiteVector R L a) v) =
      Fock.contractVector R (finiteVector R L a) v := by
  simp only [contractVector_finiteVector, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [finiteProjection_contract R i v hv]

theorem finiteProjection_normalList {L : ℕ}
    (S : List ((Fin L → R) × (Fin L → R))) (v : Fock R)
    (hv : finiteProjection R L v = v) :
    finiteProjection R L (Fock.normalList R (plainList R L S) v) =
      Fock.normalList R (plainList R L S) v := by
  induction S generalizing v with
  | nil => simpa only [plainList, List.map_nil, Fock.normalList_nil, LinearMap.id_apply] using hv
  | cons a S ih =>
      simp only [plainList] at ih
      simp only [plainList, List.map_cons, Fock.normalList_cons, List.length_map, map_add, map_smul]
      rw [finiteProjection_createVector R a.1 _ (ih v hv)]
      rw [ih _ (finiteProjection_contractVector R a.2 v hv)]

end

end Lemmata.FockCircuits.FiniteIdentity
end
end

section
-- module Solutions.OAIQ684.FockCircuits_Duality
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
attribute [-simp] _root_.Lemmata.FockCircuits.Fock.augmentation_createVector _root_.Lemmata.FockCircuits.Fock.augmentation_ι _root_.Lemmata.FockCircuits.Fock.contractionLinear_apply _root_.Lemmata.FockCircuits.Fock.creationLinear_apply _root_.Lemmata.FockCircuits.Fock.normalPair_one _root_.Lemmata.FockCircuits.Matching.evaluate_cons _root_.Lemmata.FockCircuits.Matching.evaluate_nil _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Lemmata.FockCircuits.FiniteIdentity

variable (R : Type*) [CommRing R]

open scoped BigOperators

theorem rightProjection_left_word (I : Finset ℕ) :
    rightProjection R (colourBasis R (colourIndex I ∅)) = if I = ∅ then 1 else 0 := by
  rw [colourBasis_left_word, map_list_prod, List.map_map]
  cases h : I.sort with
  | nil =>
    have hI : I = ∅ := by
      have hs := congrArg List.toFinset h
      simpa using hs
    simp [hI]
  | cons i rest =>
    have hI : I ≠ ∅ := by
      intro hI
      subst I
      simp at h
    simp [h, hI, Function.comp_def]

theorem rightProjection_right_word (I : Finset ℕ) :
    rightProjection R (colourBasis R (colourIndex ∅ I)) = Fock.basis R I := by
  rw [colourBasis_right_word, map_list_prod, List.map_map]
  simp only [Function.comp_def, rightProjection_right]
  exact (Fock.basis_eq_sorted_prod R I).symm

theorem rightProjection_colourBasis (I J : Finset ℕ) :
    rightProjection R (colourBasis R (colourIndex I J)) =
      if I = ∅ then Fock.basis R J else 0 := by
  have hm (x y : Fock R) : rightProjection R (x * y) =
      rightProjection R x * rightProjection R y := (rightProjection R).map_mul x y
  rw [← colourBasis_split, hm, rightProjection_left_word, rightProjection_right_word]
  split_ifs <;> simp

theorem colourIndex_surjective (K : Finset (ℕ ⊕ₗ ℕ)) :
    ∃ I J : Finset ℕ, colourIndex I J = K := by
  classical
  let S : Finset (ℕ ⊕ ℕ) := K.image ofLex
  refine ⟨S.toLeft, S.toRight, ?_⟩
  ext z
  cases h : ofLex z with
  | inl i =>
    have hz : z = toLex (Sum.inl i) := by
      simpa only [toLex_ofLex] using congrArg toLex h
    rw [hz]
    simp [colourIndex, S]
  | inr j =>
    have hz : z = toLex (Sum.inr j) := by
      simpa only [toLex_ofLex] using congrArg toLex h
    rw [hz]
    simp [colourIndex, S]

theorem rightProjection_coefficient (x : Fock R) (J : Finset ℕ) :
    (Fock.basis R).repr (rightProjection R x) J =
      (colourBasis R).repr x (colourIndex ∅ J) := by
  classical
  let F : Fock R →ₗ[R] R :=
    (Finsupp.lapply J).comp ((Fock.basis R).repr.toLinearMap.comp (rightProjection R).toLinearMap)
  let G : Fock R →ₗ[R] R :=
    (Finsupp.lapply (colourIndex ∅ J)).comp (colourBasis R).repr.toLinearMap
  have h : F = G := by
    apply (colourBasis R).ext
    intro K
    obtain ⟨I, T, rfl⟩ := colourIndex_surjective K
    by_cases hI : I = ∅ <;>
      simp [F, G, hI, rightProjection_colourBasis, Finsupp.single_apply,
        colourIndex_eq_iff, eq_comm]
  simpa [F, G] using LinearMap.congr_fun h x

end Lemmata.FockCircuits.FiniteIdentity
end
end

section
-- module Solutions.OAIQ684.FockCircuits_Matching
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
attribute [-simp] _root_.Lemmata.FockCircuits.FiniteIdentity.colourBasis_empty _root_.Lemmata.FockCircuits.FiniteIdentity.finiteVector_apply _root_.Lemmata.FockCircuits.FiniteIdentity.kernel_add _root_.Lemmata.FockCircuits.FiniteIdentity.kernel_smul _root_.Lemmata.FockCircuits.FiniteIdentity.leftInclusion_generator _root_.Lemmata.FockCircuits.FiniteIdentity.leftInclusion_ι _root_.Lemmata.FockCircuits.FiniteIdentity.leftParticle_single _root_.Lemmata.FockCircuits.FiniteIdentity.realize_single _root_.Lemmata.FockCircuits.FiniteIdentity.rightParticle_leftVector _root_.Lemmata.FockCircuits.FiniteIdentity.rightParticle_rightVector _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_kernel _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_left _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_right _root_.Lemmata.FockCircuits.FiniteIdentity.substitution_single _root_.Lemmata.FockCircuits.Fock.augmentation_createVector _root_.Lemmata.FockCircuits.Fock.augmentation_ι _root_.Lemmata.FockCircuits.Fock.basis_empty _root_.Lemmata.FockCircuits.Fock.basis_singleton _root_.Lemmata.FockCircuits.Fock.contractionLinear_apply _root_.Lemmata.FockCircuits.Fock.creationLinear_apply _root_.Lemmata.FockCircuits.Fock.normalPair_one _root_.Lemmata.FockCircuits.Matching.exteriorEvaluate_cons _root_.Lemmata.FockCircuits.Matching.exteriorEvaluate_nil _root_.Lemmata.FockCircuits.TwoColour.kernel_succ _root_.Lemmata.FockCircuits.TwoColour.kernel_zero _root_.Lemmata.FockCircuits.TwoColour.right_mul_factor _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

section

set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits.Matching

variable {α : Type*}

theorem term_length {A B : List α} {t : Term α} (ht : t ∈ terms A B) :
    t.remaining.length + 2 * t.pairs.length = A.length + B.length := by
  induction A generalizing B t with
  | nil =>
    simp only [terms, List.mem_singleton] at ht
    subst t
    simp
  | cons a A ih =>
    simp only [terms, List.mem_append] at ht
    rcases ht with ht | ht
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
      have h := ih hs
      simp only [unmatched, List.length_cons]
      omega
    · obtain ⟨l, hl, ht⟩ := List.mem_flatten.mp ht
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hl
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
      have h := ih hs
      have he := List.length_eraseIdx_add_one j.isLt
      simp only [paired, List.length_cons]
      omega

theorem weight_eraseIdx (ν : α → ℕ) (B : List α) (j : Fin B.length) :
    weight ν (B.eraseIdx j) + (2 * ν B[j] + 1) = weight ν B := by
  induction B with
  | nil => exact Fin.elim0 j
  | cons b B ih =>
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [Nat.add_comm]
    · simpa only [Fin.getElem_fin, Fin.val_succ, List.getElem_cons_succ,
        List.eraseIdx_cons_succ, weight_cons, Nat.add_assoc] using
        congrArg (fun n : ℕ => 2 * ν b + 1 + n) (ih j)

theorem term_energy (ν : α → ℕ) {A B : List α} {t : Term α}
    (ht : t ∈ terms A B) :
    2 * pole ν t + weight ν t.remaining = weight ν A + weight ν B := by
  induction A generalizing B t with
  | nil =>
    simp only [terms, List.mem_singleton] at ht
    subst t
    simp [pole]
  | cons a A ih =>
    simp only [terms, List.mem_append] at ht
    rcases ht with ht | ht
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
      have h := ih hs
      simp only [pole_unmatched, unmatched_remaining, weight_cons]
      omega
    · obtain ⟨l, hl, ht⟩ := List.mem_flatten.mp ht
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hl
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
      have h := ih hs
      have he := weight_eraseIdx ν B j
      simp only [pole_paired, paired_remaining, weight_cons]
      omega

theorem sum_map_eraseIdx (w : α → ℕ) (A : List α) (j : Fin A.length) :
    ((A.eraseIdx j).map w).sum + w A[j] = (A.map w).sum := by
  induction A with
  | nil => exact Fin.elim0 j
  | cons a A ih =>
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [Nat.add_comm]
    · simpa only [Fin.getElem_fin, Fin.val_succ, List.getElem_cons_succ,
        List.eraseIdx_cons_succ, List.map_cons, List.sum_cons, Nat.add_assoc] using
        congrArg (fun n : ℕ => w a + n) (ih j)

theorem term_weight_conservation (w : α → ℕ) {A B : List α} {t : Term α}
    (ht : t ∈ terms A B) :
    (t.remaining.map w).sum + (t.pairs.map fun p => w p.1 + w p.2).sum =
      (A.map w).sum + (B.map w).sum := by
  induction A generalizing B t with
  | nil =>
    simp only [terms, List.mem_singleton] at ht
    subst t
    simp
  | cons a A ih =>
    simp only [terms, List.mem_append] at ht
    rcases ht with ht | ht
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
      have h := ih hs
      simp only [unmatched, List.map_cons, List.sum_cons]
      omega
    · obtain ⟨l, hl, ht⟩ := List.mem_flatten.mp ht
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hl
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
      have h := ih hs
      have he := sum_map_eraseIdx w B j
      simp only [paired, List.map_cons, List.sum_cons]
      omega

theorem pair_mem_sources {A B : List α} {t : Term α}
    (ht : t ∈ terms A B) {p : α × α} (hp : p ∈ t.pairs) : p.1 ∈ A ∧ p.2 ∈ B := by
  induction A generalizing B t with
  | nil =>
    simp only [terms, List.mem_singleton] at ht
    subst t
    simp at hp
  | cons a A ih =>
    simp only [terms, List.mem_append] at ht
    rcases ht with ht | ht
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
      have h := ih hs hp
      exact ⟨List.mem_cons_of_mem _ h.1, h.2⟩
    · obtain ⟨l, hl, ht⟩ := List.mem_flatten.mp ht
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hl
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
      change p ∈ (a, B[j]) :: s.pairs at hp
      rcases List.mem_cons.mp hp with he | hp
      · subst p
        exact ⟨by simp, List.getElem_mem j.isLt⟩
      · have h := ih hs hp
        exact ⟨List.mem_cons_of_mem _ h.1, List.eraseIdx_subset h.2⟩

theorem length_le_weight (ν : α → ℕ) (A : List α) : A.length ≤ weight ν A := by
  induction A with
  | nil => simp
  | cons a A ih => simp only [List.length_cons, weight_cons]; omega

theorem incomplete_pole_bound (ν : α → ℕ) {A B : List α} {t : Term α}
    (ht : t ∈ terms A B) (hparity : Even (A.length + B.length))
    (hne : t.remaining ≠ []) :
    pole ν t ≤ (weight ν A + weight ν B) / 2 - 1 := by
  have hc := term_length ht
  have he := term_energy ν ht
  have hw := length_le_weight ν t.remaining
  have hn := List.length_pos_iff.mpr hne
  rw [Nat.even_iff] at hparity
  omega

variable (R : Type*) [CommRing R]

theorem term_parity {A B : List α} {t : Term α} (ht : t ∈ terms A B) :
    (-1 : R) ^ t.remaining.length = (-1 : R) ^ (A.length + B.length) := by
  have h := term_length ht
  calc
    _ = (-1 : R) ^ t.remaining.length * ((-1 : R) ^ 2) ^ t.pairs.length := by simp
    _ = (-1 : R) ^ (t.remaining.length + 2 * t.pairs.length) := by
      rw [← pow_mul, ← pow_add]
    _ = _ := by rw [h]

theorem evaluate_append (κ : α → α → R) (u v : α → OneParticle R)
    (T U : List (Term α)) (x : Fock R) :
    evaluate R κ u v (T ++ U) x =
      evaluate R κ u v T x + evaluate R κ u v U x := by
  simp [evaluate]

theorem evaluate_paired (κ : α → α → R) (u v : α → OneParticle R)
    (a b : α) (s : ℕ) (T : List (Term α)) (x : Fock R) :
    evaluate R κ u v (T.map (paired a b s)) x =
      ((-1 : R) ^ s * κ a b) • evaluate R κ u v T x := by
  induction T with
  | nil => simp
  | cons t T ih =>
    simp only [List.map_cons, evaluate_cons, coefficient_paired, paired_remaining,
      smul_add, smul_smul, ih]

theorem evaluate_unmatched (κ : α → α → R) (u v : α → OneParticle R)
    (a : α) (T : List (Term α)) (s : R)
    (h : ∀ t ∈ T, (-1 : R) ^ t.remaining.length = s) (x : Fock R) :
    evaluate R κ u v (T.map (unmatched a)) x =
      Fock.createVector R (u a) (evaluate R κ u v T x) +
        s • evaluate R κ u v T (Fock.contractVector R (v a) x) := by
  induction T with
  | nil => simp
  | cons t T ih =>
    have ht := h t (by simp)
    have hT : ∀ t ∈ T, (-1 : R) ^ t.remaining.length = s :=
      fun t ht => h t (List.mem_cons_of_mem _ ht)
    simp only [List.map_cons, evaluate_cons, coefficient_unmatched, unmatched_remaining,
      Fock.normalList_cons, List.length_map, ht]
    rw [ih hT]
    simp only [map_add, map_smul, smul_add, smul_smul]
    module

theorem evaluate_flatten (κ : α → α → R) (u v : α → OneParticle R)
    (T : List (List (Term α))) (x : Fock R) :
    evaluate R κ u v T.flatten x =
      (T.map fun t => evaluate R κ u v t x).sum := by
  induction T with
  | nil => simp
  | cons t T ih => simp [evaluate_append, ih]

theorem evaluate_terms_cons (κ : α → α → R) (u v : α → OneParticle R)
    (a : α) (A B : List α) (x : Fock R) :
    evaluate R κ u v (terms (a :: A) B) x =
      Fock.createVector R (u a) (evaluate R κ u v (terms A B) x) +
        (-1 : R) ^ (A.length + B.length) •
          evaluate R κ u v (terms A B) (Fock.contractVector R (v a) x) +
      ∑ j : Fin B.length, ((-1 : R) ^ (A.length + (j : ℕ)) * κ a B[j]) •
        evaluate R κ u v (terms A (B.eraseIdx j)) x := by
  classical
  rw [terms, evaluate_append, evaluate_unmatched R κ u v a _ _
    (fun t ht => term_parity R ht), evaluate_flatten]
  simp only [List.map_ofFn, List.sum_ofFn, Function.comp_apply, evaluate_paired]

theorem contract_normalList_map (u v : α → OneParticle R) (d : OneParticle R)
    (B : List α) (x : Fock R) :
    Fock.contractVector R d (Fock.normalList R (B.map fun a => (u a, v a)) x) =
      (∑ j : Fin B.length,
        ((-1 : R) ^ (j : ℕ) * Fock.coordinateDual R d (u B[j])) •
          Fock.normalList R ((B.eraseIdx j).map fun a => (u a, v a)) x) +
      (-1 : R) ^ B.length •
        Fock.normalList R (B.map fun a => (u a, v a)) (Fock.contractVector R d x) := by
  have h := Fock.contractVector_normalList R d (B.map fun a => (u a, v a)) x
  rw [Fock.wickDerivative_eq_sum] at h
  have hs :
      (∑ j : Fin (B.map fun a => (u a, v a)).length,
        ((-1 : R) ^ (j : ℕ) *
          Fock.coordinateDual R d (B.map fun a => (u a, v a))[j].1) •
          Fock.normalList R ((B.map fun a => (u a, v a)).eraseIdx j) x) =
      ∑ j : Fin B.length,
        ((-1 : R) ^ (j : ℕ) * Fock.coordinateDual R d (u B[j])) •
          Fock.normalList R ((B.eraseIdx j).map fun a => (u a, v a)) x := by
    apply Fintype.sum_equiv (finCongr (show
      (B.map fun a => (u a, v a)).length = B.length by simp))
    intro j
    simp [Fin.getElem_fin, List.getElem_map, List.eraseIdx_map]
  rw [hs] at h
  simpa only [List.length_map] using h

theorem normalList_product (u v : α → OneParticle R) (A B : List α) (x : Fock R) :
    Fock.normalList R (A.map fun a => (u a, v a))
        (Fock.normalList R (B.map fun a => (u a, v a)) x) =
      evaluate R (fun a b => Fock.coordinateDual R (v a) (u b)) u v (terms A B) x := by
  classical
  induction A generalizing B x with
  | nil => simp [terms, evaluate, coefficient]
  | cons a A ih =>
    rw [evaluate_terms_cons]
    simp only [List.map_cons, Fock.normalList_cons, List.length_map]
    rw [contract_normalList_map]
    simp only [map_add, map_sum, map_smul, Finset.smul_sum, smul_add, smul_smul]
    simp only [ih]
    simp only [pow_add, mul_assoc]
    module

section ChangeForm

variable {M : Type*} [AddCommGroup M] [Module R M]

theorem alternatingPart_isAlt (B : LinearMap.BilinForm R M) :
    (alternatingPart R B).IsAlt := by
  intro x
  exact sub_self (B x x)

variable {N : Type*} [AddCommGroup N] [Module R N]

theorem twist_ι_mul (B : LinearMap.BilinForm R M) (hB : B.IsAlt)
    (m : M) (x : ExteriorAlgebra R M) :
    twist R B hB (ExteriorAlgebra.ι R m * x) =
      ExteriorAlgebra.ι R m * twist R B hB x +
        CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) (B m)
          (twist R B hB x) := by
  simp only [twist, CliffordAlgebra.changeForm_ι_mul, LinearMap.neg_apply,
    map_neg, sub_neg_eq_add]

open ExteriorAlgebra in
theorem ι_mul_ιMulti_q (x : M) :
    ∀ (n : ℕ) (b : Fin n → M), ι R x * ιMulti R n b =
      ((-1 : ℤˣ) ^ n) • (ιMulti R n b * ι R x) := by
  intro n
  induction n with
  | zero => intro b; simp
  | succ n ih =>
    intro b
    rw [ιMulti_succ_apply, ← mul_assoc, show ι R x * ι R (b 0) = - (ι R (b 0) * ι R x) from
      eq_neg_of_add_eq_zero_left (ι_add_mul_swap x (b 0)), neg_mul, mul_assoc, ih (Matrix.vecTail b),
      mul_smul_comm, pow_succ, mul_neg_one, Units.neg_smul]
    simp [mul_assoc]

open ExteriorAlgebra in
/-- Absent from our Mathlib: decomposable exterior elements of degrees `m` and `n` commute up to
the sign `(-1)^(m*n)`. -/
theorem ιMulti_mul_ιMulti_anticomm_q {m n : ℕ} (a : Fin m → M) (b : Fin n → M) :
    ιMulti R m a * ιMulti R n b = ((-1 : ℤˣ) ^ (m * n)) • (ιMulti R n b * ιMulti R m a) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ιMulti_succ_apply, mul_assoc, ih (Matrix.vecTail a), mul_smul_comm, ← mul_assoc,
      ι_mul_ιMulti_q, smul_mul_assoc, ← mul_assoc, smul_smul, Nat.succ_mul, pow_add, mul_comm]

end ChangeForm

end Lemmata.FockCircuits.Matching
end
end

section
-- module Solutions.OAIQ684.FockCircuits_NormalSymbol
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
attribute [-simp] _root_.Lemmata.FockCircuits.FiniteIdentity.colourBasis_empty _root_.Lemmata.FockCircuits.FiniteIdentity.finiteVector_apply _root_.Lemmata.FockCircuits.FiniteIdentity.kernel_add _root_.Lemmata.FockCircuits.FiniteIdentity.kernel_smul _root_.Lemmata.FockCircuits.FiniteIdentity.leftInclusion_generator _root_.Lemmata.FockCircuits.FiniteIdentity.leftInclusion_ι _root_.Lemmata.FockCircuits.FiniteIdentity.leftParticle_single _root_.Lemmata.FockCircuits.FiniteIdentity.realize_single _root_.Lemmata.FockCircuits.FiniteIdentity.rightParticle_leftVector _root_.Lemmata.FockCircuits.FiniteIdentity.rightParticle_rightVector _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_kernel _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_left _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_right _root_.Lemmata.FockCircuits.FiniteIdentity.substitution_single _root_.Lemmata.FockCircuits.TwoColour.kernel_succ _root_.Lemmata.FockCircuits.TwoColour.kernel_zero _root_.Lemmata.FockCircuits.TwoColour.right_mul_factor _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

section

set_option autoImplicit false

namespace Lemmata.FockCircuits.Fock

variable (R : Type*) [CommRing R]

theorem normalPair_ι_mul (a : OneParticle R × OneParticle R)
    (x : ExteriorAlgebra R (OneParticle R × OneParticle R)) :
    normalPair R (ExteriorAlgebra.ι R a * x) = normalStep R a (normalPair R x) := by
  unfold normalPair
  rw [CliffordAlgebra.foldr_mul, CliffordAlgebra.foldr_ι]

theorem normalPair_word (L : List (OneParticle R × OneParticle R)) :
    normalPair R (L.map (ExteriorAlgebra.ι R)).prod =
      (normalList R L, (-1 : R) ^ L.length • normalList R L) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.prod_cons, normalPair_ι_mul, ih]
    apply Prod.ext
    · apply LinearMap.ext
      intro x
      change createVector R a.1 (normalList R L x) +
        (-1 : R) ^ L.length • normalList R L (contractVector R a.2 x) = _
      rfl
    · apply LinearMap.ext
      intro x
      have hs : (-1 : R) ^ L.length * (-1 : R) ^ L.length = 1 := by
        rw [← mul_pow]
        simp
      change -createVector R a.1 (((-1 : R) ^ L.length) • normalList R L x) -
        normalList R L (contractVector R a.2 x) = _
      simp only [normalList_cons, List.length_cons, LinearMap.smul_apply,
        map_smul, smul_add, smul_smul, pow_succ, mul_neg, mul_one, neg_smul,
        hs, one_smul]
      match_scalars <;>
        rcases neg_one_pow_eq_or R L.length with hsign | hsign <;>
        simp [hsign] <;> ring

theorem normalSymbol_word (L : List (OneParticle R × OneParticle R)) :
    normalSymbol R (L.map (ExteriorAlgebra.ι R)).prod = normalList R L := by
  change (normalPair R (L.map (ExteriorAlgebra.ι R)).prod).1 = _
  rw [normalPair_word]

theorem normalList_one (L : List (OneParticle R × OneParticle R)) :
    normalList R L 1 = (L.map fun a => ExteriorAlgebra.ι R a.1).prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [normalList_cons, contractVector_one, map_zero, smul_zero,
      add_zero, ih, createVector_apply, List.map_cons, List.prod_cons]

theorem augmentation_normalList_one (L : List (OneParticle R × OneParticle R)) :
    augmentation R (normalList R L 1) = if L = [] then 1 else 0 := by
  rw [normalList_one]
  cases L with
  | nil => simp
  | cons a L => simp only [List.map_cons, List.prod_cons, map_mul,
      augmentation_ι, zero_mul, List.cons_ne_nil, ite_false, if_false]

theorem augmentation_basis (I : Finset ℕ) :
    augmentation R (basis R I) = if I = ∅ then 1 else 0 := by
  classical
  by_cases hI : I = ∅
  · subst I
    simp
  have hsort : I.sort ≠ [] := by
    intro hs
    have hc : I.card = 0 := by
      simpa only [Finset.length_sort, List.length_nil] using congrArg List.length hs
    exact hI (Finset.card_eq_zero.mp hc)
  obtain ⟨i, A, hA⟩ := List.exists_cons_of_ne_nil hsort
  rw [basis_eq_sorted_prod, hA, List.map_cons, List.prod_cons, map_mul]
  simp only [generator, augmentation_ι, zero_mul, hI, ite_false, if_false]

theorem augmentation_eq_basis_empty (x : Fock R) :
    augmentation R x = (basis R).repr x ∅ := by
  have he : (augmentation R).toLinearMap = (basis R).coord ∅ := by
    apply (basis R).ext
    intro I
    change augmentation R (basis R I) = (basis R).repr (basis R I) ∅
    rw [Module.Basis.repr_self_apply]
    exact augmentation_basis R I
  exact LinearMap.congr_fun he x

end Lemmata.FockCircuits.Fock
end
end

section
-- module Solutions.OAIQ684.FockCircuits_ExteriorMatching
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
attribute [-simp] _root_.Lemmata.FockCircuits.FiniteIdentity.colourBasis_empty _root_.Lemmata.FockCircuits.FiniteIdentity.finiteVector_apply _root_.Lemmata.FockCircuits.FiniteIdentity.kernel_add _root_.Lemmata.FockCircuits.FiniteIdentity.kernel_smul _root_.Lemmata.FockCircuits.FiniteIdentity.leftInclusion_generator _root_.Lemmata.FockCircuits.FiniteIdentity.leftInclusion_ι _root_.Lemmata.FockCircuits.FiniteIdentity.leftParticle_single _root_.Lemmata.FockCircuits.FiniteIdentity.realize_single _root_.Lemmata.FockCircuits.FiniteIdentity.rightParticle_leftVector _root_.Lemmata.FockCircuits.FiniteIdentity.rightParticle_rightVector _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_kernel _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_left _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_right _root_.Lemmata.FockCircuits.FiniteIdentity.substitution_single _root_.Lemmata.FockCircuits.TwoColour.kernel_succ _root_.Lemmata.FockCircuits.TwoColour.kernel_zero _root_.Lemmata.FockCircuits.TwoColour.right_mul_factor _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

section

set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits.Matching

variable (R : Type*) [CommRing R]
variable {M : Type*} [AddCommGroup M] [Module R M]
variable {α : Type*}

theorem word_eq_ιMulti (x : α → M) (A : List α) :
    word R x A = ExteriorAlgebra.ιMulti R A.length (fun j => x A[j]) := by
  rw [ExteriorAlgebra.ιMulti_apply]
  unfold word
  simp only [Fin.getElem_fin]
  exact congrArg List.prod
    (List.ofFn_getElem_eq_map A (fun a => ExteriorAlgebra.ι R (x a))).symm

theorem word_block_exchange (x : α → M) (A C : List α) :
    word R x A * word R x C =
      ((-1 : ℤˣ) ^ (A.length * C.length)) • (word R x C * word R x A) := by
  simp only [word_eq_ιMulti]
  simpa only [Nat.mul_comm] using
    ιMulti_mul_ιMulti_anticomm_q R (fun j : Fin A.length => x A[j])
      (fun j : Fin C.length => x C[j])

theorem contract_word (x : α → M) (d : Module.Dual R M) (A : List α) :
    CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) d (word R x A) =
      ∑ j : Fin A.length, ((-1 : R) ^ (j : ℕ) * d (x A[j])) •
        word R x (A.eraseIdx j) := by
  induction A with
  | nil => simp
  | cons a A ih =>
    rw [word_cons, CliffordAlgebra.contractLeft_ι_mul, ih]
    simp only [List.length_cons]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [Fin.getElem_fin, Fin.val_zero, pow_zero, one_mul, List.getElem_cons_zero,
      List.eraseIdx_cons_zero, Fin.val_succ, List.getElem_cons_succ,
      List.eraseIdx_cons_succ, word_cons, Finset.mul_sum, Finset.smul_sum,
      Algebra.mul_smul_comm, pow_succ, mul_neg, neg_mul, mul_one, neg_smul,
      Finset.sum_neg_distrib]
    module

theorem contract_word_mul_of_zero (x : α → M) (d : Module.Dual R M)
    (A : List α) (y : ExteriorAlgebra R M) (hA : ∀ a ∈ A, d (x a) = 0) :
    CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) d (word R x A * y) =
      (-1 : R) ^ A.length •
        (word R x A * CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) d y) := by
  induction A with
  | nil => simp
  | cons a A ih =>
    have ha : d (x a) = 0 := hA a (by simp)
    have hA' : ∀ b ∈ A, d (x b) = 0 := fun b hb => hA b (List.mem_cons_of_mem _ hb)
    simp only [word_cons, mul_assoc, CliffordAlgebra.contractLeft_ι_mul,
      ha, zero_smul, zero_sub, ih hA', List.length_cons,
      Algebra.mul_smul_comm, pow_succ, mul_neg, mul_one, neg_smul]

theorem twist_word_of_zero (B : LinearMap.BilinForm R M) (hB : B.IsAlt)
    (x : α → M) (A : List α) (hA : ∀ a ∈ A, ∀ b ∈ A, B (x a) (x b) = 0) :
    twist R B hB (word R x A) = word R x A := by
  induction A with
  | nil => simp
  | cons a A ih =>
    have hAA : ∀ b ∈ A, ∀ c ∈ A, B (x b) (x c) = 0 :=
      fun b hb c hc => hA b (List.mem_cons_of_mem _ hb) c (List.mem_cons_of_mem _ hc)
    have haA : ∀ b ∈ A, B (x a) (x b) = 0 :=
      fun b hb => hA a (by simp) b (List.mem_cons_of_mem _ hb)
    rw [word_cons, twist_ι_mul, ih hAA, contract_word]
    have hz : (∑ j : Fin A.length, ((-1 : R) ^ (j : ℕ) * B (x a) (x A[j])) •
        word R x (A.eraseIdx j)) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [haA A[j] (List.getElem_mem j.isLt), mul_zero, zero_smul]
    rw [hz, add_zero]

theorem exteriorEvaluate_append (κ : α → α → R) (x : α → M)
    (T U : List (Term α)) :
    exteriorEvaluate R κ x (T ++ U) = exteriorEvaluate R κ x T + exteriorEvaluate R κ x U := by
  simp [exteriorEvaluate]

theorem exteriorEvaluate_unmatched (κ : α → α → R) (x : α → M)
    (a : α) (T : List (Term α)) :
    exteriorEvaluate R κ x (T.map (unmatched a)) =
      ExteriorAlgebra.ι R (x a) * exteriorEvaluate R κ x T := by
  induction T with
  | nil => simp
  | cons t T ih =>
    simp only [List.map_cons, exteriorEvaluate_cons, coefficient_unmatched,
      unmatched_remaining, word_cons, ih, mul_add, Algebra.mul_smul_comm]

theorem exteriorEvaluate_paired (κ : α → α → R) (x : α → M)
    (a b : α) (s : ℕ) (T : List (Term α)) :
    exteriorEvaluate R κ x (T.map (paired a b s)) =
      ((-1 : R) ^ s * κ a b) • exteriorEvaluate R κ x T := by
  induction T with
  | nil => simp
  | cons t T ih =>
    simp only [List.map_cons, exteriorEvaluate_cons, coefficient_paired,
      paired_remaining, smul_add, smul_smul, ih]

theorem exteriorEvaluate_flatten (κ : α → α → R) (x : α → M)
    (T : List (List (Term α))) :
    exteriorEvaluate R κ x T.flatten = (T.map fun t => exteriorEvaluate R κ x t).sum := by
  induction T with
  | nil => simp
  | cons t T ih => simp [exteriorEvaluate_append, ih]

theorem exteriorEvaluate_terms_cons (κ : α → α → R) (x : α → M)
    (a : α) (A B : List α) :
    exteriorEvaluate R κ x (terms (a :: A) B) =
      ExteriorAlgebra.ι R (x a) * exteriorEvaluate R κ x (terms A B) +
        ∑ j : Fin B.length, ((-1 : R) ^ (A.length + (j : ℕ)) * κ a B[j]) •
          exteriorEvaluate R κ x (terms A (B.eraseIdx j)) := by
  rw [terms, exteriorEvaluate_append, exteriorEvaluate_unmatched, exteriorEvaluate_flatten]
  simp only [List.map_ofFn, List.sum_ofFn, Function.comp_apply, exteriorEvaluate_paired]

theorem twist_word_product (B : LinearMap.BilinForm R M) (hB : B.IsAlt)
    (x : α → M) (A C : List α)
    (hAA : ∀ a ∈ A, ∀ b ∈ A, B (x a) (x b) = 0)
    (hCC : ∀ a ∈ C, ∀ b ∈ C, B (x a) (x b) = 0) :
    twist R B hB (word R x A * word R x C) =
      exteriorEvaluate R (fun a b => B (x a) (x b)) x (terms A C) := by
  classical
  induction A generalizing C with
  | nil => simp [terms, exteriorEvaluate, coefficient, twist_word_of_zero R B hB x C hCC]
  | cons a A ih =>
    have hAA' : ∀ b ∈ A, ∀ c ∈ A, B (x b) (x c) = 0 :=
      fun b hb c hc => hAA b (List.mem_cons_of_mem _ hb) c (List.mem_cons_of_mem _ hc)
    have haA : ∀ b ∈ A, B (x a) (x b) = 0 :=
      fun b hb => hAA a (by simp) b (List.mem_cons_of_mem _ hb)
    have hcomm : twist R B hB
        (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) (B (x a))
          (word R x A * word R x C)) =
        CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) (B (x a))
          (twist R B hB (word R x A * word R x C)) := by
      simpa only [twist] using CliffordAlgebra.changeForm_contractLeft
        (negative_form_zero R B hB) (B (x a)) (word R x A * word R x C)
    have hd : (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) (B (x a)))
        (twist R B hB (word R x A * word R x C)) =
        ∑ j : Fin C.length, ((-1 : R) ^ (A.length + (j : ℕ)) * B (x a) (x C[j])) •
          exteriorEvaluate R (fun b c => B (x b) (x c)) x (terms A (C.eraseIdx j)) := by
      rw [← hcomm, contract_word_mul_of_zero R x (B (x a)) A _ haA, contract_word]
      simp only [Finset.mul_sum, Algebra.mul_smul_comm, map_smul, map_sum,
        Finset.smul_sum, smul_smul, pow_add, mul_assoc]
      apply Finset.sum_congr rfl
      intro j hj
      have hCC' : ∀ b ∈ C.eraseIdx j, ∀ c ∈ C.eraseIdx j, B (x b) (x c) = 0 :=
        fun b hb c hc => hCC b (List.eraseIdx_subset hb) c (List.eraseIdx_subset hc)
      rw [ih (C.eraseIdx j) hAA' hCC']
    rw [word_cons, mul_assoc, twist_ι_mul, hd, ih C hAA' hCC, exteriorEvaluate_terms_cons]

theorem exterior_matching_exchange (B : LinearMap.BilinForm R M) (hB : B.IsAlt)
    (x : α → M) (A C : List α)
    (hAA : ∀ a ∈ A, ∀ b ∈ A, B (x a) (x b) = 0)
    (hCC : ∀ a ∈ C, ∀ b ∈ C, B (x a) (x b) = 0) :
    exteriorEvaluate R (fun a b => B (x a) (x b)) x (terms A C) =
      ((-1 : ℤˣ) ^ (A.length * C.length)) •
        exteriorEvaluate R (fun a b => B (x a) (x b)) x (terms C A) := by
  rw [← twist_word_product R B hB x A C hAA hCC,
    ← twist_word_product R B hB x C A hCC hAA, word_block_exchange]
  simp only [Units.smul_def, map_zsmul]

theorem full_matching_vacuum (u v : α → OneParticle R) (A C : List α) :
    Fock.augmentation R
        (Fock.normalList R (A.map fun a => (u a, v a))
          (Fock.normalList R (C.map fun a => (u a, v a)) 1)) =
      ((terms A C).map fun t =>
        if t.remaining = [] then
          coefficient R (fun a b => Fock.coordinateDual R (v a) (u b)) t else 0).sum := by
  rw [normalList_product]
  simp only [evaluate, map_list_sum, List.map_map, Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  simp only [map_smul, Fock.augmentation_normalList_one, List.map_eq_nil_iff]
  by_cases h : t.remaining = [] <;> simp [h, smul_eq_mul]

end Lemmata.FockCircuits.Matching
end
end

section
-- module Solutions.OAIQ684.FockCircuits_PartialCancellation
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

section

set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits.FiniteIdentity

variable (R : Type*) [CommRing R]

theorem upperBound_mono {p : LaurentPolynomial R} {a b : ℤ}
    (hp : UpperBound R p a) (hab : a ≤ b) : UpperBound R p b :=
  fun i hi => (hp i hi).trans hab

theorem lowerBound_mono {p : LaurentPolynomial R} {a b : ℤ}
    (hp : LowerBound R p a) (hab : b ≤ a) : LowerBound R p b :=
  fun i hi => hab.trans (hp i hi)

theorem upperBound_add {p q : LaurentPolynomial R} {a : ℤ}
    (hp : UpperBound R p a) (hq : UpperBound R q a) : UpperBound R (p + q) a := by
  intro i hi
  have h : i ∈ p.coeff.support ∪ q.coeff.support :=
    Finsupp.support_add (by simpa only [AddMonoidAlgebra.coeff_add] using hi)
  rcases Finset.mem_union.mp h with hi | hi
  · exact hp i hi
  · exact hq i hi

theorem lowerBound_add {p q : LaurentPolynomial R} {a : ℤ}
    (hp : LowerBound R p a) (hq : LowerBound R q a) : LowerBound R (p + q) a := by
  intro i hi
  have h : i ∈ p.coeff.support ∪ q.coeff.support :=
    Finsupp.support_add (by simpa only [AddMonoidAlgebra.coeff_add] using hi)
  rcases Finset.mem_union.mp h with hi | hi
  · exact hp i hi
  · exact hq i hi

theorem multiplier_upperBound (d : ℕ) :
    UpperBound R (((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) ^ d) (2 * (d : ℤ)) := by
  have hT : UpperBound R (LaurentPolynomial.T 2) 2 := by
    simpa using upperBound_monomial R 1 2 2 le_rfl
  have hC : UpperBound R (-1) 2 := by
    simpa using upperBound_monomial R (-1) 0 2 (by omega)
  have hs : UpperBound R ((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) 2 := by
    simpa only [sub_eq_add_neg] using upperBound_add R hT hC
  induction d with
  | zero => simpa using upperBound_monomial R 1 0 0 le_rfl
  | succ d ih =>
    simpa only [pow_succ, Nat.cast_succ, Nat.cast_add, Nat.cast_one, mul_add, mul_one] using
      upperBound_mul R ih hs

theorem multiplier_lowerBound (d : ℕ) :
    LowerBound R (((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) ^ d) 0 := by
  have hT : LowerBound R (LaurentPolynomial.T 2) 0 := by
    simpa using lowerBound_monomial R 1 2 0 (by omega)
  have hC : LowerBound R (-1) 0 := by
    simpa using lowerBound_monomial R (-1) 0 0 le_rfl
  have hs : LowerBound R ((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) 0 := by
    simpa only [sub_eq_add_neg] using lowerBound_add R hT hC
  induction d with
  | zero => simpa using lowerBound_monomial R 1 0 0 le_rfl
  | succ d ih =>
    rw [pow_succ]
    simpa only [zero_add] using lowerBound_mul R ih hs

theorem list_prod_power_factors {α : Type*} (P : List α) (s : LaurentPolynomial R)
    (p : α → ℕ) (f : α → LaurentPolynomial R) :
    (P.map fun x => s ^ p x * f x).prod =
      s ^ (P.map p).sum * (P.map f).prod := by
  induction P with
  | nil => simp
  | cons x P ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ih, pow_add]
    ring

theorem weighted_product_factor {α : Type*} (P : List α) (s : LaurentPolynomial R)
    (p : α → ℕ) (f : α → LaurentPolynomial R) (d : ℕ) (hp : (P.map p).sum ≤ d) :
    s ^ d * (P.map f).prod =
      s ^ (d - (P.map p).sum) * (P.map fun x => s ^ p x * f x).prod := by
  rw [list_prod_power_factors R P s p f, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hp]

theorem upperBound_list_prod {α : Type*} (P : List α) (f : α → LaurentPolynomial R)
    (hf : ∀ p ∈ P, UpperBound R (f p) 0) : UpperBound R (P.map f).prod 0 := by
  induction P with
  | nil => simpa using upperBound_monomial R 1 0 0 le_rfl
  | cons p P ih =>
    have hP : ∀ q ∈ P, UpperBound R (f q) 0 :=
      fun q hq => hf q (List.mem_cons_of_mem _ hq)
    simpa using upperBound_mul R (hf p (by simp)) (ih hP)

theorem lowerBound_list_prod {α : Type*} (P : List α) (f : α → LaurentPolynomial R)
    (hf : ∀ p ∈ P, LowerBound R (f p) 0) : LowerBound R (P.map f).prod 0 := by
  induction P with
  | nil => simpa using lowerBound_monomial R 1 0 0 le_rfl
  | cons p P ih =>
    have hP : ∀ q ∈ P, LowerBound R (f q) 0 :=
      fun q hq => hf q (List.mem_cons_of_mem _ hq)
    simpa using lowerBound_mul R (hf p (by simp)) (ih hP)

theorem product_difference_upperBound {α : Type*} (P : List α)
    (f g : α → LaurentPolynomial R) (a : ℤ)
    (hf : ∀ p ∈ P, UpperBound R (f p) 0)
    (hg : ∀ p ∈ P, UpperBound R (g p) 0)
    (he : ∀ p ∈ P, UpperBound R (f p - g p) a) :
    UpperBound R ((P.map f).prod - (P.map g).prod) a := by
  induction P with
  | nil => simp
  | cons p P ih =>
    have hfP : ∀ q ∈ P, UpperBound R (f q) 0 :=
      fun q hq => hf q (List.mem_cons_of_mem _ hq)
    have hgP : ∀ q ∈ P, UpperBound R (g q) 0 :=
      fun q hq => hg q (List.mem_cons_of_mem _ hq)
    have heP : ∀ q ∈ P, UpperBound R (f q - g q) a :=
      fun q hq => he q (List.mem_cons_of_mem _ hq)
    have h₁ := upperBound_mul R (he p (by simp)) (upperBound_list_prod R P f hfP)
    have h₂ := upperBound_mul R (hg p (by simp)) (ih hfP hgP heP)
    simp only [List.map_cons, List.prod_cons]
    have hsplit : f p * (P.map f).prod - g p * (P.map g).prod =
        (f p - g p) * (P.map f).prod + g p * ((P.map f).prod - (P.map g).prod) := by ring
    rw [hsplit]
    exact upperBound_add R (by simpa using h₁) (by simpa using h₂)

theorem product_difference_lowerBound {α : Type*} (P : List α)
    (f g : α → LaurentPolynomial R) (a : ℤ)
    (hf : ∀ p ∈ P, LowerBound R (f p) 0)
    (hg : ∀ p ∈ P, LowerBound R (g p) 0)
    (he : ∀ p ∈ P, LowerBound R (f p - g p) a) :
    LowerBound R ((P.map f).prod - (P.map g).prod) a := by
  induction P with
  | nil => simp
  | cons p P ih =>
    have hfP : ∀ q ∈ P, LowerBound R (f q) 0 :=
      fun q hq => hf q (List.mem_cons_of_mem _ hq)
    have hgP : ∀ q ∈ P, LowerBound R (g q) 0 :=
      fun q hq => hg q (List.mem_cons_of_mem _ hq)
    have heP : ∀ q ∈ P, LowerBound R (f q - g q) a :=
      fun q hq => he q (List.mem_cons_of_mem _ hq)
    have h₁ := lowerBound_mul R (he p (by simp)) (lowerBound_list_prod R P f hfP)
    have h₂ := lowerBound_mul R (hg p (by simp)) (ih hfP hgP heP)
    simp only [List.map_cons, List.prod_cons]
    have hsplit : f p * (P.map f).prod - g p * (P.map g).prod =
        (f p - g p) * (P.map f).prod + g p * ((P.map f).prod - (P.map g).prod) := by ring
    rw [hsplit]
    exact lowerBound_add R (by simpa using h₁) (by simpa using h₂)

theorem pairConstant_upperBound (p : ℕ × ℕ) : UpperBound R (pairConstant R p) 0 := by
  simpa [pairConstant] using upperBound_monomial R (Fock.contractionCoefficient p.1 p.2 : R) 0 0 le_rfl

theorem neg_pairConstant_lowerBound (p : ℕ × ℕ) : LowerBound R (-pairConstant R p) 0 := by
  simpa [pairConstant] using lowerBound_monomial R (-(Fock.contractionCoefficient p.1 p.2 : R)) 0 0 le_rfl

theorem forward_products_difference (L N : ℕ) (P : List (ℕ × ℕ)) (hN : N < L)
    (hP : ∀ p ∈ P, p.2 ≤ N) :
    UpperBound R ((P.map (clearedForward R L)).prod - (P.map (pairConstant R)).prod)
      (-2 * ((L - N : ℕ) : ℤ)) := by
  have he : ∀ p ∈ P, UpperBound R (clearedForward R L p - pairConstant R p)
      (-2 * ((L - N : ℕ) : ℤ)) := by
    intro p hp
    have hn := hP p hp
    exact upperBound_mono R (forwardContraction_cleared R L p.1 p.2 (by omega)) (by omega)
  apply product_difference_upperBound R P (clearedForward R L) (pairConstant R) _
  · intro p hp
    have he0 := upperBound_mono R (he p hp) (show -2 * ((L - N : ℕ) : ℤ) ≤ 0 by omega)
    simpa using upperBound_add R he0 (pairConstant_upperBound R p)
  · intro p hp
    exact pairConstant_upperBound R p
  · exact he

theorem reverse_products_difference (L N : ℕ) (P : List (ℕ × ℕ)) (hN : N < L)
    (hP : ∀ p ∈ P, p.1 ≤ N) :
    LowerBound R ((P.map (clearedReverse R L)).prod - (P.map fun p => -pairConstant R p).prod)
      (2 * ((L - N : ℕ) : ℤ)) := by
  have he : ∀ p ∈ P, LowerBound R (clearedReverse R L p - (-pairConstant R p))
      (2 * ((L - N : ℕ) : ℤ)) := by
    intro p hp
    have hm := hP p hp
    have h := reverseContraction_cleared R L p.1 p.2 (by omega)
    exact lowerBound_mono R (by simpa only [clearedReverse, pairConstant, sub_neg_eq_add] using h)
      (by omega)
  apply product_difference_lowerBound R P (clearedReverse R L) (fun p => -pairConstant R p) _
  · intro p hp
    have he0 := lowerBound_mono R (he p hp) (show 0 ≤ 2 * ((L - N : ℕ) : ℤ) by omega)
    simpa using lowerBound_add R he0 (neg_pairConstant_lowerBound R p)
  · intro p hp
    exact neg_pairConstant_lowerBound R p
  · exact he

theorem forward_products_constantTerm (L N : ℕ) (P : List (ℕ × ℕ)) (hN : N < L)
    (hP : ∀ p ∈ P, p.2 ≤ N) (u v : LaurentPolynomial R) (a b : ℤ)
    (hu : UpperBound R u a) (hv : UpperBound R v b)
    (hmargin : a - 2 * ((L - N : ℕ) : ℤ) + b < 0) :
    (u * (P.map (clearedForward R L)).prod * v).coeff 0 =
      (u * (P.map (pairConstant R)).prod * v).coeff 0 := by
  have he := forward_products_difference R L N P hN hP
  have hz := constantTerm_eq_zero_of_upperBound R
    (upperBound_mul R (upperBound_mul R hu he) hv) hmargin
  have hsplit : u * (P.map (clearedForward R L)).prod * v -
        u * (P.map (pairConstant R)).prod * v =
      u * ((P.map (clearedForward R L)).prod - (P.map (pairConstant R)).prod) * v := by ring
  have h : (u * (P.map (clearedForward R L)).prod * v -
      u * (P.map (pairConstant R)).prod * v).coeff 0 = 0 := by rw [hsplit]; exact hz
  simpa only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, sub_eq_zero] using h

theorem reverse_products_constantTerm (L N : ℕ) (P : List (ℕ × ℕ)) (hN : N < L)
    (hP : ∀ p ∈ P, p.1 ≤ N) (u v : LaurentPolynomial R) (a b : ℤ)
    (hu : LowerBound R u a) (hv : LowerBound R v b)
    (hmargin : 0 < a + 2 * ((L - N : ℕ) : ℤ) + b) :
    (u * (P.map (clearedReverse R L)).prod * v).coeff 0 =
      (u * (P.map fun p => -pairConstant R p).prod * v).coeff 0 := by
  have he := reverse_products_difference R L N P hN hP
  have hz := constantTerm_eq_zero_of_lowerBound R
    (lowerBound_mul R (lowerBound_mul R hu he) hv) hmargin
  have hsplit : u * (P.map (clearedReverse R L)).prod * v -
        u * (P.map fun p => -pairConstant R p).prod * v =
      u * ((P.map (clearedReverse R L)).prod - (P.map fun p => -pairConstant R p).prod) * v := by ring
  have h : (u * (P.map (clearedReverse R L)).prod * v -
      u * (P.map fun p => -pairConstant R p).prod * v).coeff 0 = 0 := by rw [hsplit]; exact hz
  simpa only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, sub_eq_zero] using h

theorem constantTerm_mul_of_nonnegative {p q : LaurentPolynomial R}
    (hp : LowerBound R p 0) (hq : LowerBound R q 0) :
    (p * q).coeff 0 = p.coeff 0 * q.coeff 0 := by
  classical
  rw [AddMonoidAlgebra.coeff_mul_apply_left]
  unfold Finsupp.sum
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i hi hi0
    have hpi := hp i hi
    have hz : q.coeff (-i + 0) = 0 := by
      by_contra h
      have := hq (-i + 0) (Finsupp.mem_support_iff.mpr h)
      omega
    change p.coeff i * q.coeff (-i + 0) = 0
    rw [hz, mul_zero]
  · intro h
    have hp0 := Finsupp.notMem_support_iff.mp h
    simp [hp0]

theorem constantTerm_list_prod_of_nonnegative {α : Type*} (P : List α)
    (f : α → LaurentPolynomial R) (hf : ∀ p ∈ P, LowerBound R (f p) 0) :
    (P.map f).prod.coeff 0 = (P.map fun p => (f p).coeff 0).prod := by
  induction P with
  | nil => simp
  | cons p P ih =>
    have hP : ∀ q ∈ P, LowerBound R (f q) 0 :=
      fun q hq => hf q (List.mem_cons_of_mem _ hq)
    simp only [List.map_cons, List.prod_cons]
    rw [constantTerm_mul_of_nonnegative R (hf p (by simp)) (lowerBound_list_prod R P f hP), ih hP]

theorem multiplier_constantTerm (d : ℕ) :
    (((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1 : LaurentPolynomial R) ^ d).coeff 0 = (-1 : R) ^ d := by
  have hs : LowerBound R ((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) 0 := by
    simpa using multiplier_lowerBound R 1
  have hc : ((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1 : LaurentPolynomial R).coeff 0 = -1 := by simp
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, constantTerm_mul_of_nonnegative R (multiplier_lowerBound R d) hs, ih, hc, pow_succ]

theorem reverseMonomial_constantTerm (m n k : ℕ) :
    (reverseMonomial R m n k).coeff 0 =
      if k = m then ((negativeCoefficient n k * positiveCoefficient m k : ℤ) : R) else 0 := by
  have he : 2 * ((k : ℤ) - m) = 0 ↔ k = m := by omega
  simp only [reverseMonomial, ← LaurentPolynomial.single_eq_C_mul_T,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply, he]

theorem reverseContraction_constantTerm (L m n : ℕ) (hmL : m < L) :
    (reverseTail R 0 L m n).coeff 0 = (Fock.contractionCoefficient n m : R) := by
  classical
  simp only [reverseTail, Nat.Ico_zero_eq_range, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, reverseMonomial_constantTerm]
  rw [Finset.sum_eq_single m]
  · simp [positiveCoefficient, negativeCoefficient, Fock.contractionCoefficient, Nat.add_comm]
  · intro k hk hkm
    simp [hkm]
  · intro h
    exact (h (Finset.mem_range.mpr hmL)).elim

theorem forward_product_upperBound (L : ℕ) (P : List (ℕ × ℕ)) :
    UpperBound R (P.map fun p => forwardTail R 0 L p.1 p.2).prod
      (-2 * (poleSum P : ℤ)) := by
  induction P with
  | nil => simpa [poleSum] using upperBound_monomial R 1 0 0 le_rfl
  | cons p P ih =>
    simp only [List.map_cons, List.prod_cons]
    have he : -2 * ((p.1 : ℤ) + p.2 + 1) + -2 * (poleSum P : ℤ) =
        -2 * (poleSum (p :: P) : ℤ) := by rw [poleSum_cons]; push_cast <;> ring
    rw [← he]
    exact upperBound_mul R (forwardContraction_upperBound R L p.1 p.2) ih

theorem full_forward_constantTerm (L : ℕ) (P : List (ℕ × ℕ)) (d : ℕ)
    (hpole : poleSum P = d + 1) :
    (((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) ^ d *
      (P.map fun p => forwardTail R 0 L p.1 p.2).prod).coeff 0 = 0 := by
  apply constantTerm_eq_zero_of_upperBound R
    (upperBound_mul R (multiplier_upperBound R d) (forward_product_upperBound R L P))
  omega

theorem full_reverse_constantTerm (L : ℕ) (P : List (ℕ × ℕ)) (d : ℕ)
    (hP : ∀ p ∈ P, p.1 < L) :
    (((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) ^ d *
      (P.map fun p => reverseTail R 0 L p.1 p.2).prod).coeff 0 =
      (-1 : R) ^ d * (P.map fun p => (Fock.contractionCoefficient p.2 p.1 : R)).prod := by
  have hnonneg : ∀ p ∈ P, LowerBound R (reverseTail R 0 L p.1 p.2) 0 :=
    fun p hp => reverseContraction_lowerBound R L p.1 p.2
  rw [constantTerm_mul_of_nonnegative R (multiplier_lowerBound R d)
    (lowerBound_list_prod R P _ hnonneg), multiplier_constantTerm,
    constantTerm_list_prod_of_nonnegative R P _ hnonneg]
  congr 1
  congr 1
  apply List.map_congr_left
  intro p hp
  exact reverseContraction_constantTerm R L p.1 p.2 (hP p hp)

theorem contraction_product_reversal (P : List (ℕ × ℕ)) :
    (P.map fun p => (Fock.contractionCoefficient p.2 p.1 : R)).prod *
        (-1 : R) ^ poleSum P =
      (-1 : R) ^ P.length * (P.map fun p => (Fock.contractionCoefficient p.1 p.2 : R)).prod := by
  induction P with
  | nil => simp [poleSum]
  | cons p P ih =>
    have hp : (Fock.contractionCoefficient p.2 p.1 : R) * (-1 : R) ^ (p.1 + p.2 + 1) =
        -(Fock.contractionCoefficient p.1 p.2 : R) := by
      simpa only [Int.coe_castRingHom, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] using
        congrArg (Int.castRingHom R) (contraction_reversal_sign p.1 p.2)
    simp only [List.map_cons, List.prod_cons, poleSum_cons, List.length_cons]
    rw [pow_add]
    calc
      _ = ((Fock.contractionCoefficient p.2 p.1 : R) * (-1 : R) ^ (p.1 + p.2 + 1)) *
          ((P.map fun q => (Fock.contractionCoefficient q.2 q.1 : R)).prod * (-1 : R) ^ poleSum P) := by ring
      _ = _ := by rw [hp, ih, pow_succ]; ring

theorem two_poleSum (P : List (ℕ × ℕ)) :
    2 * poleSum P = pairedLeftWeight P + pairedRightWeight P := by
  induction P with
  | nil => simp [poleSum, pairedLeftWeight, pairedRightWeight]
  | cons p P ih =>
    simp only [poleSum_cons, pairedLeftWeight, pairedRightWeight,
      List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem pairedLeftWeight_positive {P : List (ℕ × ℕ)} (hP : P ≠ []) :
    0 < pairedLeftWeight P := by
  cases P with
  | nil => exact (hP rfl).elim
  | cons p P => simp only [pairedLeftWeight, List.map_cons, List.sum_cons]; omega

theorem pairedRightWeight_positive {P : List (ℕ × ℕ)} (hP : P ≠ []) :
    0 < pairedRightWeight P := by
  cases P with
  | nil => exact (hP rfl).elim
  | cons p P => simp only [pairedRightWeight, List.map_cons, List.sum_cons]; omega

theorem pairedLeftWeight_mem {P : List (ℕ × ℕ)} {p : ℕ × ℕ} (hp : p ∈ P) :
    2 * p.1 + 1 ≤ pairedLeftWeight P := by
  change 2 * p.1 + 1 ≤ (P.map fun q => 2 * q.1 + 1).sum
  apply List.single_le_sum (fun x _ => Nat.zero_le x)
  exact List.mem_map.mpr ⟨p, hp, rfl⟩

theorem pairedRightWeight_mem {P : List (ℕ × ℕ)} {p : ℕ × ℕ} (hp : p ∈ P) :
    2 * p.2 + 1 ≤ pairedRightWeight P := by
  change 2 * p.2 + 1 ≤ (P.map fun q => 2 * q.2 + 1).sum
  apply List.single_le_sum (fun x _ => Nat.zero_le x)
  exact List.mem_map.mpr ⟨p, hp, rfl⟩

theorem cutoff_partial_replacements (L e W w d : ℕ) (P : List (ℕ × ℕ))
    (hpole : poleSum P ≤ d) (hdegree : 2 * d + 2 = W + w)
    (hleft : pairedLeftWeight P ≤ w) (hright : pairedRightWeight P ≤ W)
    (hw : w ≤ W) (hcut : e + W ≤ 2 * L)
    (v : LaurentPolynomial R)
    (hvUpper : UpperBound R v ((e : ℤ) - (w - pairedLeftWeight P : ℕ)))
    (hvLower : LowerBound R v (-(e : ℤ) - (w - pairedLeftWeight P : ℕ))) :
    ((((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) ^ d *
        (P.map fun p => forwardTail R 0 L p.1 p.2).prod * v).coeff 0 =
      (((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) ^ (d - poleSum P) *
        (P.map (pairConstant R)).prod * v).coeff 0) ∧
    ((((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) ^ d *
        (P.map fun p => reverseTail R 0 L p.1 p.2).prod * v).coeff 0 =
      (((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) ^ (d - poleSum P) *
        (P.map fun p => -pairConstant R p).prod * v).coeff 0) := by
  classical
  by_cases hP : P = []
  · subst P
    simp [poleSum]
  have hleftPos := pairedLeftWeight_positive hP
  have hrightPos := pairedRightWeight_positive hP
  have hpoles := two_poleSum P
  let A := (pairedLeftWeight P - 1) / 2
  let B := (pairedRightWeight P - 1) / 2
  have hA : A < L := by dsimp [A]; omega
  have hB : B < L := by dsimp [B]; omega
  have hPA : ∀ p ∈ P, p.1 ≤ A := by
    intro p hp
    have h := pairedLeftWeight_mem hp
    dsimp [A]
    omega
  have hPB : ∀ p ∈ P, p.2 ≤ B := by
    intro p hp
    have h := pairedRightWeight_mem hp
    dsimp [B]
    omega
  constructor
  · rw [weighted_product_factor R P ((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1)
      (fun p => p.1 + p.2 + 1) (fun p => forwardTail R 0 L p.1 p.2) d hpole]
    apply forward_products_constantTerm R L B P hB hPB
      (((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) ^ (d - poleSum P)) v
      (2 * ((d - poleSum P : ℕ) : ℤ)) ((e : ℤ) - (w - pairedLeftWeight P : ℕ))
      (multiplier_upperBound R _) hvUpper
    dsimp [A, B] at *
    omega
  · rw [weighted_product_factor R P ((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1)
      (fun p => p.1 + p.2 + 1) (fun p => reverseTail R 0 L p.1 p.2) d hpole]
    apply reverse_products_constantTerm R L A P hA hPA
      (((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) ^ (d - poleSum P)) v
      0 (-(e : ℤ) - (w - pairedLeftWeight P : ℕ)) (multiplier_lowerBound R _) hvLower
    dsimp [A, B] at *
    omega

end Lemmata.FockCircuits.FiniteIdentity
end
end

section
-- module Solutions.OAIQ684.FockCircuits_LaurentExterior
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
attribute [-simp] _root_.Lemmata.FockCircuits.FiniteIdentity.colourBasis_empty _root_.Lemmata.FockCircuits.FiniteIdentity.finiteVector_apply _root_.Lemmata.FockCircuits.FiniteIdentity.kernel_smul _root_.Lemmata.FockCircuits.FiniteIdentity.leftInclusion_generator _root_.Lemmata.FockCircuits.FiniteIdentity.leftInclusion_ι _root_.Lemmata.FockCircuits.FiniteIdentity.leftParticle_single _root_.Lemmata.FockCircuits.FiniteIdentity.rightParticle_leftVector _root_.Lemmata.FockCircuits.FiniteIdentity.rightParticle_rightVector _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_kernel _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_left _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_right _root_.Lemmata.FockCircuits.Fock.augmentation_createVector _root_.Lemmata.FockCircuits.Fock.augmentation_ι _root_.Lemmata.FockCircuits.Fock.contractionLinear_apply _root_.Lemmata.FockCircuits.Fock.creationLinear_apply _root_.Lemmata.FockCircuits.Fock.normalPair_one _root_.Lemmata.FockCircuits.Matching.evaluate_cons _root_.Lemmata.FockCircuits.Matching.evaluate_nil _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

section

set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits.FiniteIdentity

variable (R : Type*) [CommRing R]

theorem degreeBound_add {dir a : ℤ} {p q : LaurentPolynomial R}
    (hp : DegreeBound R dir p a) (hq : DegreeBound R dir q a) :
    DegreeBound R dir (p + q) a := by
  intro n hn
  have h : n ∈ p.coeff.support ∪ q.coeff.support :=
    Finsupp.support_add (by simpa only [AddMonoidAlgebra.coeff_add] using hn)
  rcases Finset.mem_union.mp h with hn | hn
  · exact hp n hn
  · exact hq n hn

theorem degreeBound_mul {dir a b : ℤ} {p q : LaurentPolynomial R}
    (hp : DegreeBound R dir p a) (hq : DegreeBound R dir q b) :
    DegreeBound R dir (p * q) (a + b) := by
  classical
  intro n hn
  by_contra h
  have hz : (p * q).coeff n = 0 := by
    rw [AddMonoidAlgebra.coeff_mul]
    unfold Finsupp.sum
    apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    have hi' := hp i hi
    have hj' := hq j hj
    have hij : i + j ≠ n := by
      intro he
      subst n
      rw [mul_add] at h
      omega
    simp [hij]
  exact (Finsupp.mem_support_iff.mp hn) hz

theorem degreeBound_sum {ι : Type*} (s : Finset ι) (f : ι → LaurentPolynomial R)
    (dir a : ℤ) (hf : ∀ i ∈ s, DegreeBound R dir (f i) a) :
    DegreeBound R dir (∑ i ∈ s, f i) a := by
  classical
  intro n hn
  by_contra h
  have hz : (∑ i ∈ s, f i).coeff n = 0 := by
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro i hi
    by_contra hni
    exact h (hf i hi n (Finsupp.mem_support_iff.mpr hni))
  exact (Finsupp.mem_support_iff.mp hn) hz

theorem degreeBound_zsmul {dir a : ℤ} {p : LaurentPolynomial R}
    (hp : DegreeBound R dir p a) (z : ℤ) : DegreeBound R dir (z • p) a := by
  intro n hn
  apply hp n
  apply Finsupp.mem_support_iff.mpr
  intro hz
  have h : (z • p).coeff n = 0 := by
    change z • p.coeff n = 0
    rw [hz, smul_zero]
  exact (Finsupp.mem_support_iff.mp hn) h

theorem degreeBound_monomial (dir : ℤ) (c : R) (n a : ℤ) (hn : dir * n ≤ a) :
    DegreeBound R dir (LaurentPolynomial.C c * LaurentPolynomial.T n) a := by
  intro i hi
  have he : i = n := Finset.mem_singleton.mp (LaurentPolynomial.support_C_mul_T c n hi)
  simpa only [he] using hn

variable {ι M : Type*} [LinearOrder ι] [AddCommGroup M] [Module (LaurentPolynomial R) M]

theorem exteriorWeight_union (ω : ι → ℤ) {I J : Finset ι} (hIJ : Disjoint I J) :
    exteriorWeight ω (I ∪ J) = exteriorWeight ω I + exteriorWeight ω J := by
  exact Finset.sum_union hIJ

theorem exteriorBound_add (b : Module.Basis ι (LaurentPolynomial R) M)
    (dir : ℤ) (ω : ι → ℤ) (a : ℤ) {x y : ExteriorAlgebra (LaurentPolynomial R) M}
    (hx : ExteriorBound R b dir ω a x) (hy : ExteriorBound R b dir ω a y) :
    ExteriorBound R b dir ω a (x + y) := by
  intro I
  simp only [map_add, Finsupp.add_apply]
  exact degreeBound_add R (hx I) (hy I)

theorem exteriorBound_sum (b : Module.Basis ι (LaurentPolynomial R) M)
    (dir : ℤ) (ω : ι → ℤ) (a : ℤ) {κ : Type*} (s : Finset κ)
    (f : κ → ExteriorAlgebra (LaurentPolynomial R) M)
    (hf : ∀ k ∈ s, ExteriorBound R b dir ω a (f k)) :
    ExteriorBound R b dir ω a (∑ k ∈ s, f k) := by
  intro I
  simp only [map_sum, Finsupp.finsetSum_apply]
  exact degreeBound_sum R s (fun k => b.ExteriorAlgebra.repr (f k) I) dir _
    (fun k hk => hf k hk I)

theorem exteriorBound_zsmul (b : Module.Basis ι (LaurentPolynomial R) M)
    (dir : ℤ) (ω : ι → ℤ) (a : ℤ) {x : ExteriorAlgebra (LaurentPolynomial R) M}
    (hx : ExteriorBound R b dir ω a x) (z : ℤ) : ExteriorBound R b dir ω a (z • x) := by
  intro I
  simp only [map_zsmul, Finsupp.smul_apply]
  exact degreeBound_zsmul R (hx I) z

theorem exteriorBound_scalar_basis (b : Module.Basis ι (LaurentPolynomial R) M)
    (dir : ℤ) (ω : ι → ℤ) (a : ℤ) (I : Finset ι) (c : LaurentPolynomial R)
    (hc : DegreeBound R dir c (exteriorWeight ω I + a)) :
    ExteriorBound R b dir ω a (c • b.ExteriorAlgebra I) := by
  classical
  intro J
  by_cases hIJ : I = J
  · subst J
    simpa only [map_smul, Finsupp.smul_apply, Module.Basis.repr_self_apply,
      ite_true, if_true, smul_eq_mul, mul_one] using hc
  · simp only [map_smul, Finsupp.smul_apply, Module.Basis.repr_self_apply,
      hIJ, ite_false, if_false, smul_eq_mul, mul_zero]
    exact degreeBound_zero R dir _

theorem exteriorBasis_product (b : Module.Basis ι (LaurentPolynomial R) M)
    {I J : Finset ι} (hIJ : Disjoint I J) :
    ∃ ε : ℤˣ, b.ExteriorAlgebra I * b.ExteriorAlgebra J = ε • b.ExteriorAlgebra (I ∪ J) := by
  have hd : Disjoint (Set.powersetCard.ofCard (s := I) rfl).val
      (Set.powersetCard.ofCard (s := J) rfl).val := hIJ
  refine ⟨(Set.powersetCard.permOfDisjoint hd).sign, ?_⟩
  simpa only [Set.powersetCard.coe_disjUnion, Finset.disjUnion_eq_union,
    Set.powersetCard.val_ofCard] using ExteriorAlgebra.basis_mul_of_disjoint b
      (Set.powersetCard.ofCard (s := I) rfl) (Set.powersetCard.ofCard (s := J) rfl) hd

theorem exteriorBound_scalar_basis_mul (b : Module.Basis ι (LaurentPolynomial R) M)
    (dir : ℤ) (ω : ι → ℤ) (a a' : ℤ) (I J : Finset ι)
    (c d : LaurentPolynomial R)
    (hc : DegreeBound R dir c (exteriorWeight ω I + a))
    (hd : DegreeBound R dir d (exteriorWeight ω J + a')) :
    ExteriorBound R b dir ω (a + a')
      ((c • b.ExteriorAlgebra I) * (d • b.ExteriorAlgebra J)) := by
  classical
  by_cases hIJ : Disjoint I J
  · obtain ⟨ε, hε⟩ := exteriorBasis_product R b hIJ
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, hε, Units.smul_def, smul_comm]
    apply exteriorBound_zsmul R b dir ω (a + a') _ (ε : ℤ)
    apply exteriorBound_scalar_basis R b dir ω (a + a') (I ∪ J) (c * d)
    have hp := degreeBound_mul R hc hd
    have he : exteriorWeight ω I + a + (exteriorWeight ω J + a') =
        exteriorWeight ω (I ∪ J) + (a + a') := by
      rw [exteriorWeight_union ω hIJ]
      ring
    simpa only [he] using hp
  · have hz : b.ExteriorAlgebra I * b.ExteriorAlgebra J = 0 := by
      exact ExteriorAlgebra.basis_mul_of_not_disjoint b
        (Set.powersetCard.ofCard (s := I) rfl) (Set.powersetCard.ofCard (s := J) rfl) hIJ
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, hz, smul_zero]
    exact exteriorBound_zero R b dir ω (a + a')

theorem exteriorBound_mul (b : Module.Basis ι (LaurentPolynomial R) M)
    (dir : ℤ) (ω : ι → ℤ) {a a' : ℤ} {x y : ExteriorAlgebra (LaurentPolynomial R) M}
    (hx : ExteriorBound R b dir ω a x) (hy : ExteriorBound R b dir ω a' y) :
    ExteriorBound R b dir ω (a + a') (x * y) := by
  classical
  have hex (z : ExteriorAlgebra (LaurentPolynomial R) M) : z =
      ∑ I ∈ (b.ExteriorAlgebra.repr z).support,
        b.ExteriorAlgebra.repr z I • b.ExteriorAlgebra I := by
    simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using
      (b.ExteriorAlgebra.linearCombination_repr z).symm
  rw [hex x, hex y, Finset.sum_mul]
  apply exteriorBound_sum R b dir ω (a + a')
  intro I hI
  rw [Finset.mul_sum]
  apply exteriorBound_sum R b dir ω (a + a')
  intro J hJ
  exact exteriorBound_scalar_basis_mul R b dir ω a a' I J _ _ (hx I) (hy J)

theorem sourceBound_add {a : ℤ} {x y : Fock (LaurentPolynomial R)}
    (hx : SourceBound R a x) (hy : SourceBound R a y) : SourceBound R a (x + y) :=
  ⟨exteriorBound_add R _ _ _ _ hx.1 hy.1, exteriorBound_add R _ _ _ _ hx.2 hy.2⟩

theorem sourceBound_sum {κ : Type*} (s : Finset κ) (f : κ → Fock (LaurentPolynomial R))
    (a : ℤ) (hf : ∀ i ∈ s, SourceBound R a (f i)) : SourceBound R a (∑ i ∈ s, f i) :=
  ⟨exteriorBound_sum R _ _ _ _ s f (fun i hi => (hf i hi).1),
    exteriorBound_sum R _ _ _ _ s f (fun i hi => (hf i hi).2)⟩

theorem sourceBound_mul {a b : ℤ} {x y : Fock (LaurentPolynomial R)}
    (hx : SourceBound R a x) (hy : SourceBound R b y) : SourceBound R (a + b) (x * y) := by
  refine ⟨?_, exteriorBound_mul R _ _ _ hx.2 hy.2⟩
  simpa only [neg_add] using exteriorBound_mul R _ _ _ hx.1 hy.1

theorem sourceBound_one : SourceBound R 0 1 := by
  have he : (colourParticleBasis R).ExteriorAlgebra ∅ = 1 := by
    exact (Fock.exteriorBasis_eq_sorted_prod (LaurentPolynomial R) _ ∅).trans (by simp)
  have hbound (dir : ℤ) (ω : (ℕ ⊕ₗ ℕ) → ℤ) :
      ExteriorBound R (colourParticleBasis R) dir ω 0 1 := by
    have hc : DegreeBound R dir (1 : LaurentPolynomial R) (exteriorWeight ω ∅ + 0) := by
      simpa only [exteriorWeight, Finset.sum_empty, zero_add,
        map_one, LaurentPolynomial.T_zero, one_mul] using
          degreeBound_monomial R dir 1 0 0 (by simp)
    simpa only [one_smul, he] using
      exteriorBound_scalar_basis R (colourParticleBasis R) dir ω 0 ∅ 1 hc
  exact ⟨by simpa only [neg_zero] using hbound 1 leftGrade, hbound (-1) rightGrade⟩

theorem colourBasis_left_singleton (k : ℕ) :
    (colourParticleBasis R).ExteriorAlgebra {toLex (Sum.inl k)} =
      TwoColour.left (LaurentPolynomial R) k := by
  rw [ExteriorAlgebra.basis_apply_ofCard _ (Finset.card_singleton _)]
  simp [ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_succ_apply,
    Set.powersetCard.ofFinEmbEquiv_symm_apply, colourParticleBasis,
    Module.Basis.reindex_apply, Finsupp.coe_basisSingleOne,
    Equiv.natSumNatEquivNat_apply, TwoColour.left, Fock.generator]

theorem colourBasis_right_singleton (k : ℕ) :
    (colourParticleBasis R).ExteriorAlgebra {toLex (Sum.inr k)} =
      TwoColour.right (LaurentPolynomial R) k := by
  rw [ExteriorAlgebra.basis_apply_ofCard _ (Finset.card_singleton _)]
  simp [ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_succ_apply,
    Set.powersetCard.ofFinEmbEquiv_symm_apply, colourParticleBasis,
    Module.Basis.reindex_apply, Finsupp.coe_basisSingleOne,
    Equiv.natSumNatEquivNat_apply, TwoColour.right, Fock.generator]

theorem sourceBound_left_monomial (k : ℕ) (a : ℤ) (c : R) (e : ℤ)
    (he : -a ≤ e ∧ e ≤ 2 * (k : ℤ) + 1 - a) :
    SourceBound R a
      ((LaurentPolynomial.C c * LaurentPolynomial.T e) • TwoColour.left (LaurentPolynomial R) k) := by
  rw [← colourBasis_left_singleton]
  constructor
  · apply exteriorBound_scalar_basis R (colourParticleBasis R) 1 leftGrade (-a)
    apply degreeBound_monomial
    simp only [exteriorWeight, Finset.sum_singleton, leftGrade, ofLex_toLex, one_mul]
    omega
  · apply exteriorBound_scalar_basis R (colourParticleBasis R) (-1) rightGrade a
    apply degreeBound_monomial
    simp only [exteriorWeight, Finset.sum_singleton, rightGrade, ofLex_toLex, zero_add]
    omega

theorem sourceBound_right_monomial (k : ℕ) (a : ℤ) (c : R) (e : ℤ)
    (he : -(2 * (k : ℤ) + 1) - a ≤ e ∧ e ≤ -a) :
    SourceBound R a
      ((LaurentPolynomial.C c * LaurentPolynomial.T e) • TwoColour.right (LaurentPolynomial R) k) := by
  rw [← colourBasis_right_singleton]
  constructor
  · apply exteriorBound_scalar_basis R (colourParticleBasis R) 1 leftGrade (-a)
    apply degreeBound_monomial
    simp only [exteriorWeight, Finset.sum_singleton, leftGrade, ofLex_toLex, zero_add, one_mul]
    exact he.2
  · apply exteriorBound_scalar_basis R (colourParticleBasis R) (-1) rightGrade a
    apply degreeBound_monomial
    simp only [exteriorWeight, Finset.sum_singleton, rightGrade, ofLex_toLex]
    omega

theorem sourceBound_left (k : ℕ) : SourceBound R 0 (TwoColour.left (LaurentPolynomial R) k) := by
  simpa using sourceBound_left_monomial R k 0 1 0 (by omega)

theorem sourceBound_right (k : ℕ) : SourceBound R 0 (TwoColour.right (LaurentPolynomial R) k) := by
  simpa using sourceBound_right_monomial R k 0 1 0 (by omega)

theorem sourceBound_kernel (L : ℕ) : SourceBound R 0 (TwoColour.kernel (LaurentPolynomial R) L) := by
  induction L with
  | zero => simpa using sourceBound_one R
  | succ L ih =>
    rw [TwoColour.kernel_succ]
    have hp : SourceBound R 0
        (TwoColour.left (LaurentPolynomial R) L * TwoColour.right (LaurentPolynomial R) L) := by
      simpa only [zero_add] using sourceBound_mul R (sourceBound_left R L) (sourceBound_right R L)
    simpa only [zero_add, TwoColour.factor] using
      sourceBound_mul R (sourceBound_add R (sourceBound_one R) hp) ih

theorem sourceBound_scaledSymbol (L m : ℕ) :
    SourceBound R (2 * (m : ℤ) + 1) (scaledSymbol R L m) := by
  unfold scaledSymbol
  rw [TwoColour.createVector_left, TwoColour.createVector_right]
  apply sourceBound_add R
  · apply sourceBound_sum R Finset.univ _ (2 * (m : ℤ) + 1)
    intro k hk
    exact sourceBound_left_monomial R k (2 * (m : ℤ) + 1) _ _ (by omega)
  · apply sourceBound_sum R Finset.univ _ (2 * (m : ℤ) + 1)
    intro k hk
    exact sourceBound_right_monomial R k (2 * (m : ℤ) + 1) _ _ (by omega)

theorem sourceBound_unscaledSymbol (L m : ℕ) : SourceBound R 0 (unscaledSymbol R L m) := by
  unfold unscaledSymbol
  rw [TwoColour.createVector_left, TwoColour.createVector_right]
  apply sourceBound_add R
  · apply sourceBound_sum R Finset.univ _ 0
    intro k hk
    simpa using sourceBound_left_monomial R k 0 (positiveCoefficient m k : R) 0 (by omega)
  · apply sourceBound_sum R Finset.univ _ 0
    intro k hk
    simpa using sourceBound_right_monomial R k 0 (negativeCoefficient m k : R) 0 (by omega)

theorem sourceBound_sourceSymbol (L : ℕ) (i : ℕ ⊕ ℕ) :
    SourceBound R (sourceWeight i) (sourceSymbol R L i) := by
  cases i with
  | inl m => exact sourceBound_scaledSymbol R L m
  | inr m => exact sourceBound_unscaledSymbol R L m

theorem sourceBound_product (L : ℕ) (A : List (ℕ ⊕ ℕ)) :
    SourceBound R (A.map sourceWeight).sum (A.map (sourceSymbol R L)).prod := by
  induction A with
  | nil => simpa using sourceBound_one R
  | cons a A ih =>
    simpa only [List.map_cons, List.sum_cons, List.prod_cons] using
      sourceBound_mul R (sourceBound_sourceSymbol R L a) ih

theorem sourceBound_remainder (L : ℕ) (A : List (ℕ ⊕ ℕ)) :
    SourceBound R (A.map sourceWeight).sum
      ((A.map (sourceSymbol R L)).prod * TwoColour.kernel (LaurentPolynomial R) L) := by
  simpa only [add_zero] using
    sourceBound_mul R (sourceBound_product R L A) (sourceBound_kernel R L)

theorem colour_images_disjoint (I J : Finset ℕ) :
    Disjoint (I.image fun i => toLex (Sum.inl i : ℕ ⊕ ℕ))
      (J.image fun j => toLex (Sum.inr j : ℕ ⊕ ℕ)) := by
  apply Finset.disjoint_left.mpr
  intro x hx hx'
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hx'
  have h := congrArg ofLex he
  cases h

theorem exteriorWeight_left_colourIndex (I J : Finset ℕ) :
    exteriorWeight leftGrade (colourIndex I J) = (doubledEnergy I : ℤ) := by
  have hL : Function.Injective (fun i : ℕ => toLex (Sum.inl i : ℕ ⊕ ℕ)) := by
    intro i j h
    exact Sum.inl.inj (congrArg ofLex h)
  have hR : Function.Injective (fun i : ℕ => toLex (Sum.inr i : ℕ ⊕ ℕ)) := by
    intro i j h
    exact Sum.inr.inj (congrArg ofLex h)
  unfold exteriorWeight colourIndex
  rw [Finset.sum_union (colour_images_disjoint I J),
    Finset.sum_image (fun _ _ _ _ h => hL h), Finset.sum_image (fun _ _ _ _ h => hR h)]
  simp only [leftGrade, ofLex_toLex, Finset.sum_const_zero, add_zero,
    doubledEnergy, Nat.cast_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  simp only [Nat.cast_one]

theorem exteriorWeight_right_colourIndex (I J : Finset ℕ) :
    exteriorWeight rightGrade (colourIndex I J) = (doubledEnergy J : ℤ) := by
  have hL : Function.Injective (fun i : ℕ => toLex (Sum.inl i : ℕ ⊕ ℕ)) := by
    intro i j h
    exact Sum.inl.inj (congrArg ofLex h)
  have hR : Function.Injective (fun i : ℕ => toLex (Sum.inr i : ℕ ⊕ ℕ)) := by
    intro i j h
    exact Sum.inr.inj (congrArg ofLex h)
  unfold exteriorWeight colourIndex
  rw [Finset.sum_union (colour_images_disjoint I J),
    Finset.sum_image (fun _ _ _ _ h => hL h), Finset.sum_image (fun _ _ _ _ h => hR h)]
  simp only [rightGrade, ofLex_toLex, Finset.sum_const_zero, zero_add,
    doubledEnergy, Nat.cast_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  simp only [Nat.cast_one]

theorem remainder_coefficient_bounds (L : ℕ) (A : List (ℕ ⊕ ℕ)) (I J : Finset ℕ) :
    UpperBound R
      ((colourBasis (LaurentPolynomial R)).repr
        ((A.map (sourceSymbol R L)).prod * TwoColour.kernel (LaurentPolynomial R) L)
        (colourIndex I J))
      ((doubledEnergy I : ℤ) - (A.map sourceWeight).sum) ∧
    LowerBound R
      ((colourBasis (LaurentPolynomial R)).repr
        ((A.map (sourceSymbol R L)).prod * TwoColour.kernel (LaurentPolynomial R) L)
        (colourIndex I J))
      (-(doubledEnergy J : ℤ) - (A.map sourceWeight).sum) := by
  have h := sourceBound_remainder R L A
  constructor
  · intro n hn
    have hn' : n ∈ ((colourParticleBasis R).ExteriorAlgebra.repr
        ((A.map (sourceSymbol R L)).prod * TwoColour.kernel (LaurentPolynomial R) L)
        (colourIndex I J)).coeff.support := hn
    have he := h.1 (colourIndex I J) n hn'
    rw [exteriorWeight_left_colourIndex] at he
    simpa only [one_mul, sub_eq_add_neg] using he
  · intro n hn
    have hn' : n ∈ ((colourParticleBasis R).ExteriorAlgebra.repr
        ((A.map (sourceSymbol R L)).prod * TwoColour.kernel (LaurentPolynomial R) L)
        (colourIndex I J)).coeff.support := hn
    have he := h.2 (colourIndex I J) n hn'
    rw [exteriorWeight_right_colourIndex] at he
    omega

theorem normal_remainder_kernel (L : ℕ) (A : List (ℕ ⊕ ℕ)) :
    Fock.normalList (LaurentPolynomial R)
        (TwoColour.colouredList (LaurentPolynomial R) L (A.map (sourceCoefficients R L)))
        (TwoColour.kernel (LaurentPolynomial R) L) =
      (A.map (sourceSymbol R L)).prod * TwoColour.kernel (LaurentPolynomial R) L := by
  rw [TwoColour.normalList_kernel]
  congr 1
  unfold TwoColour.colouredProduct
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro i hi
  cases i <;> rfl

theorem normal_remainder_coefficient_bounds (L : ℕ) (A : List (ℕ ⊕ ℕ)) (I J : Finset ℕ) :
    let p := (colourBasis (LaurentPolynomial R)).repr
      (Fock.normalList (LaurentPolynomial R)
        (TwoColour.colouredList (LaurentPolynomial R) L (A.map (sourceCoefficients R L)))
        (TwoColour.kernel (LaurentPolynomial R) L)) (colourIndex I J)
    UpperBound R p ((doubledEnergy I : ℤ) - (A.map sourceWeight).sum) ∧
      LowerBound R p (-(doubledEnergy J : ℤ) - (A.map sourceWeight).sum) := by
  dsimp only
  rw [normal_remainder_kernel]
  exact remainder_coefficient_bounds R L A I J

end Lemmata.FockCircuits.FiniteIdentity
end
end

section
-- module Solutions.OAIQ684.FockCircuits_KernelScaling
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
attribute [-simp] _root_.Lemmata.FockCircuits.FiniteIdentity.colourBasis_empty _root_.Lemmata.FockCircuits.FiniteIdentity.finiteVector_apply _root_.Lemmata.FockCircuits.FiniteIdentity.kernel_smul _root_.Lemmata.FockCircuits.FiniteIdentity.leftInclusion_generator _root_.Lemmata.FockCircuits.FiniteIdentity.leftInclusion_ι _root_.Lemmata.FockCircuits.FiniteIdentity.leftParticle_single _root_.Lemmata.FockCircuits.FiniteIdentity.rightParticle_leftVector _root_.Lemmata.FockCircuits.FiniteIdentity.rightParticle_rightVector _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_kernel _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_left _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_right _root_.Lemmata.FockCircuits.Fock.augmentation_createVector _root_.Lemmata.FockCircuits.Fock.augmentation_ι _root_.Lemmata.FockCircuits.Fock.contractionLinear_apply _root_.Lemmata.FockCircuits.Fock.creationLinear_apply _root_.Lemmata.FockCircuits.Fock.normalPair_one _root_.Lemmata.FockCircuits.Matching.evaluate_cons _root_.Lemmata.FockCircuits.Matching.evaluate_nil _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

section

set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits.FiniteIdentity

variable (R : Type*) [CommRing R]

theorem dilationBy_colour_generator (ω : (ℕ ⊕ₗ ℕ) → ℤ) (i : ℕ ⊕ₗ ℕ) :
    dilationBy R ω (ExteriorAlgebra.ι R (colourParticles R i)) =
      LaurentPolynomial.T (R := R) (ω i) •
        ExteriorAlgebra.ι (LaurentPolynomial R) (colourParticles (LaurentPolynomial R) i) := by
  simp only [dilationBy, ExteriorAlgebra.lift_ι_apply, LinearMap.comp_apply,
    LinearMap.restrictScalars_apply, dilationParticleBy, Module.Basis.constr_basis, map_smul]

theorem dilationBy_colour_word (ω : (ℕ ⊕ₗ ℕ) → ℤ) (A : List (ℕ ⊕ₗ ℕ)) :
    dilationBy R ω (A.map fun i => ExteriorAlgebra.ι R (colourParticles R i)).prod =
      LaurentPolynomial.T (R := R) (A.map ω).sum •
        (A.map fun i => ExteriorAlgebra.ι (LaurentPolynomial R)
          (colourParticles (LaurentPolynomial R) i)).prod := by
  induction A with
  | nil => simp
  | cons i A ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, map_mul,
      dilationBy_colour_generator, ih, smul_mul_assoc, mul_smul_comm,
      smul_smul, LaurentPolynomial.T_add]
    congr 1
    ring

theorem dilationBy_colourBasis (ω : (ℕ ⊕ₗ ℕ) → ℤ) (I : Finset (ℕ ⊕ₗ ℕ)) :
    dilationBy R ω (colourBasis R I) =
      LaurentPolynomial.T (R := R) (exteriorWeight ω I) •
        colourBasis (LaurentPolynomial R) I := by
  change dilationBy R ω ((colourParticles R).ExteriorAlgebra I) =
    LaurentPolynomial.T (R := R) (exteriorWeight ω I) •
      (colourParticles (LaurentPolynomial R)).ExteriorAlgebra I
  rw [Fock.exteriorBasis_eq_sorted_prod R,
    Fock.exteriorBasis_eq_sorted_prod (LaurentPolynomial R), dilationBy_colour_word]
  have hs : exteriorWeight ω I = (I.sort.map ω).sum := by
    simpa only [exteriorWeight, Finset.sort_toFinset] using
      List.sum_toFinset ω (I.sort_nodup (· ≤ ·))
  rw [← hs]

theorem dilationBy_coefficient (ω : (ℕ ⊕ₗ ℕ) → ℤ) (x : Fock R) (I : Finset (ℕ ⊕ₗ ℕ)) :
    (colourBasis (LaurentPolynomial R)).repr (dilationBy R ω x) I =
      LaurentPolynomial.C ((colourBasis R).repr x I) *
        LaurentPolynomial.T (R := R) (exteriorWeight ω I) := by
  let f : Fock R →ₗ[R] LaurentPolynomial R :=
    (Finsupp.lapply I).comp
      (((colourBasis (LaurentPolynomial R)).repr.toLinearMap.restrictScalars R).comp
        (dilationBy R ω).toLinearMap)
  let g : Fock R →ₗ[R] LaurentPolynomial R :=
    (LinearMap.mulRight R (LaurentPolynomial.T (R := R) (exteriorWeight ω I))).comp
      ((Algebra.linearMap R (LaurentPolynomial R)).comp ((colourBasis R).coord I))
  have hfg : f = g := by
    apply (colourBasis R).ext
    intro J
    change (colourBasis (LaurentPolynomial R)).repr (dilationBy R ω (colourBasis R J)) I =
      algebraMap R (LaurentPolynomial R) ((colourBasis R).repr (colourBasis R J) I) *
        LaurentPolynomial.T (R := R) (exteriorWeight ω I)
    rw [dilationBy_colourBasis]
    simp only [map_smul, Finsupp.smul_apply, Module.Basis.repr_self_apply, smul_eq_mul]
    by_cases hJI : J = I
    · subst J
      simp
    · simp [hJI]
  have he := LinearMap.congr_fun hfg x
  change (colourBasis (LaurentPolynomial R)).repr (dilationBy R ω x) I =
    algebraMap R (LaurentPolynomial R) ((colourBasis R).repr x I) *
      LaurentPolynomial.T (R := R) (exteriorWeight ω I) at he
  simpa only [LaurentPolynomial.C_eq_algebraMap] using he

theorem dilation_colour_generator (i : ℕ ⊕ₗ ℕ) :
    dilation R (ExteriorAlgebra.ι R (colourParticles R i)) =
      LaurentPolynomial.T (R := R) (balanceGrade i) •
        ExteriorAlgebra.ι (LaurentPolynomial R) (colourParticles (LaurentPolynomial R) i) :=
  dilationBy_colour_generator R balanceGrade i

theorem dilation_coefficient (x : Fock R) (I : Finset (ℕ ⊕ₗ ℕ)) :
    (colourBasis (LaurentPolynomial R)).repr (dilation R x) I =
      LaurentPolynomial.C ((colourBasis R).repr x I) *
        LaurentPolynomial.T (R := R) (exteriorWeight balanceGrade I) :=
  dilationBy_coefficient R balanceGrade x I

theorem shifted_dilation_generator (i : ℕ ⊕ₗ ℕ) (a : ℤ) (c : R) :
    LaurentPolynomial.T (R := R) (-a) •
        dilation R (c • ExteriorAlgebra.ι R (colourParticles R i)) =
      (LaurentPolynomial.C c * LaurentPolynomial.T (R := R) (balanceGrade i - a)) •
        ExteriorAlgebra.ι (LaurentPolynomial R) (colourParticles (LaurentPolynomial R) i) := by
  rw [map_smul, dilation_colour_generator]
  have htower (u : LaurentPolynomial R) (z : Fock (LaurentPolynomial R)) :
      c • (u • z) = (LaurentPolynomial.C c * u) • z := by
    have hc : c • u = LaurentPolynomial.C c * u := by
      rw [Algebra.smul_def, LaurentPolynomial.C_eq_algebraMap]
    calc
      _ = (c • u) • z := (smul_assoc c u z).symm
      _ = _ := by rw [hc]
  rw [htower, smul_smul]
  have hs : LaurentPolynomial.T (R := R) (-a) *
      (LaurentPolynomial.C c * LaurentPolynomial.T (R := R) (balanceGrade i)) =
      LaurentPolynomial.C c * LaurentPolynomial.T (R := R) (balanceGrade i - a) := by
    calc
      _ = LaurentPolynomial.C c *
          (LaurentPolynomial.T (R := R) (-a) * LaurentPolynomial.T (R := R) (balanceGrade i)) := by ring
      _ = _ := by rw [← LaurentPolynomial.T_add]; congr 2; omega
  rw [hs]

theorem shifted_dilation_left (k : ℕ) (a : ℤ) (c : R) :
    LaurentPolynomial.T (R := R) (-a) • dilation R (c • TwoColour.left R k) =
      (LaurentPolynomial.C c * LaurentPolynomial.T (R := R) (2 * (k : ℤ) + 1 - a)) •
        TwoColour.left (LaurentPolynomial R) k := by
  simpa [colourParticles, balanceGrade, leftGrade, rightGrade,
    Module.Basis.reindex_apply, Finsupp.coe_basisSingleOne,
    Equiv.natSumNatEquivNat_apply, TwoColour.left, Fock.generator] using
      shifted_dilation_generator R (toLex (Sum.inl k)) a c

theorem shifted_dilation_right (k : ℕ) (a : ℤ) (c : R) :
    LaurentPolynomial.T (R := R) (-a) • dilation R (c • TwoColour.right R k) =
      (LaurentPolynomial.C c * LaurentPolynomial.T (R := R) (-(2 * (k : ℤ) + 1) - a)) •
        TwoColour.right (LaurentPolynomial R) k := by
  simpa [colourParticles, balanceGrade, leftGrade, rightGrade,
    Module.Basis.reindex_apply, Finsupp.coe_basisSingleOne,
    Equiv.natSumNatEquivNat_apply, TwoColour.right, Fock.generator] using
      shifted_dilation_generator R (toLex (Sum.inr k)) a c

theorem dilation_left (k : ℕ) :
    dilation R (TwoColour.left R k) =
      LaurentPolynomial.T (R := R) (2 * (k : ℤ) + 1) • TwoColour.left (LaurentPolynomial R) k := by
  simpa using shifted_dilation_left R k 0 1

theorem dilation_right (k : ℕ) :
    dilation R (TwoColour.right R k) =
      LaurentPolynomial.T (R := R) (-(2 * (k : ℤ) + 1)) • TwoColour.right (LaurentPolynomial R) k := by
  simpa using shifted_dilation_right R k 0 1

theorem dilation_kernel (L : ℕ) :
    dilation R (TwoColour.kernel R L) = TwoColour.kernel (LaurentPolynomial R) L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [TwoColour.kernel_succ, map_mul, ih, TwoColour.kernel_succ]
    congr 1
    simp only [TwoColour.factor, map_add, map_one, map_mul, dilation_left, dilation_right,
      smul_mul_assoc, mul_smul_comm, smul_smul, ← LaurentPolynomial.T_add,
      add_neg_cancel, neg_add_cancel, LaurentPolynomial.T_zero, one_smul]

theorem scaledSymbol_eq_dilation (L m : ℕ) :
    scaledSymbol R L m = LaurentPolynomial.T (R := R) (-(2 * (m : ℤ) + 1)) •
      dilation R (plainSymbol R L m) := by
  unfold scaledSymbol plainSymbol
  simp only [TwoColour.createVector_left, TwoColour.createVector_right,
    map_add, map_sum, smul_add, Finset.smul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro k hk
    have he : 2 * ((k : ℤ) - m) = 2 * (k : ℤ) + 1 - (2 * (m : ℤ) + 1) := by ring
    simpa only [scaledPositive, he] using
      (shifted_dilation_left R k (2 * (m : ℤ) + 1) (positiveCoefficient m k : R)).symm
  · apply Finset.sum_congr rfl
    intro k hk
    have he : -2 * ((k : ℤ) + m + 1) = -(2 * (k : ℤ) + 1) - (2 * (m : ℤ) + 1) := by ring
    simpa only [scaledNegative, he] using
      (shifted_dilation_right R k (2 * (m : ℤ) + 1) (negativeCoefficient m k : R)).symm

theorem scaledProduct_eq_dilation (L : ℕ) (A : List ℕ) :
    (A.map (scaledSymbol R L)).prod = LaurentPolynomial.T (R := R) (-wordWeight A) •
      dilation R (A.map (plainSymbol R L)).prod := by
  induction A with
  | nil => simp [wordWeight]
  | cons m A ih =>
    simp only [List.map_cons, List.prod_cons, scaledSymbol_eq_dilation, ih, map_mul,
      smul_mul_assoc, mul_smul_comm, smul_smul, ← LaurentPolynomial.T_add,
      wordWeight_cons]
    congr 2
    ring

theorem scaledKernelWord_eq_dilation (L : ℕ) (A : List ℕ) :
    (A.map (scaledSymbol R L)).prod * TwoColour.kernel (LaurentPolynomial R) L =
      LaurentPolynomial.T (R := R) (-wordWeight A) •
        dilation R ((A.map (plainSymbol R L)).prod * TwoColour.kernel R L) := by
  rw [scaledProduct_eq_dilation, smul_mul_assoc, map_mul, dilation_kernel]

theorem balanceGrade_colourIndex (I J : Finset ℕ) :
    exteriorWeight balanceGrade (colourIndex I J) =
      (doubledEnergy I : ℤ) - (doubledEnergy J : ℤ) := by
  simp only [exteriorWeight, balanceGrade, Finset.sum_sub_distrib]
  exact congrArg₂ (· - ·) (exteriorWeight_left_colourIndex I J)
    (exteriorWeight_right_colourIndex I J)

theorem scaledKernelWord_coefficient (L : ℕ) (A : List ℕ) (I J : Finset ℕ) :
    (colourBasis (LaurentPolynomial R)).repr
        ((A.map (scaledSymbol R L)).prod * TwoColour.kernel (LaurentPolynomial R) L)
        (colourIndex I J) =
      LaurentPolynomial.C
          ((colourBasis R).repr ((A.map (plainSymbol R L)).prod * TwoColour.kernel R L)
            (colourIndex I J)) *
        LaurentPolynomial.T (R := R) ((doubledEnergy I : ℤ) - doubledEnergy J - wordWeight A) := by
  rw [scaledKernelWord_eq_dilation, map_smul, Finsupp.smul_apply, smul_eq_mul,
    dilation_coefficient, balanceGrade_colourIndex]
  calc
    _ = LaurentPolynomial.C _ *
        (LaurentPolynomial.T (R := R) (-wordWeight A) *
          LaurentPolynomial.T (R := R) ((doubledEnergy I : ℤ) - doubledEnergy J)) := by ring
    _ = _ := by rw [← LaurentPolynomial.T_add]; congr 2; omega

theorem constantEmbedding_coefficient (x : Fock R) (I : Finset (ℕ ⊕ₗ ℕ)) :
    (colourBasis (LaurentPolynomial R)).repr (constantEmbedding R x) I =
      LaurentPolynomial.C ((colourBasis R).repr x I) := by
  simpa only [exteriorWeight, Finset.sum_const_zero, LaurentPolynomial.T_zero, mul_one] using
    dilationBy_coefficient R (fun _ => 0) x I

theorem constantEmbedding_left (k : ℕ) :
    constantEmbedding R (TwoColour.left R k) = TwoColour.left (LaurentPolynomial R) k := by
  simpa [colourParticles, Module.Basis.reindex_apply, Finsupp.coe_basisSingleOne,
    Equiv.natSumNatEquivNat_apply, TwoColour.left, Fock.generator] using
      dilationBy_colour_generator R (fun _ => 0) (toLex (Sum.inl k))

theorem constantEmbedding_right (k : ℕ) :
    constantEmbedding R (TwoColour.right R k) = TwoColour.right (LaurentPolynomial R) k := by
  simpa [colourParticles, Module.Basis.reindex_apply, Finsupp.coe_basisSingleOne,
    Equiv.natSumNatEquivNat_apply, TwoColour.right, Fock.generator] using
      dilationBy_colour_generator R (fun _ => 0) (toLex (Sum.inr k))

theorem constantEmbedding_kernel (L : ℕ) :
    constantEmbedding R (TwoColour.kernel R L) = TwoColour.kernel (LaurentPolynomial R) L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [TwoColour.kernel_succ, map_mul, ih, TwoColour.kernel_succ]
    simp only [TwoColour.factor, map_add, map_one, map_mul,
      constantEmbedding_left, constantEmbedding_right]

theorem constantEmbedding_plainSymbol (L m : ℕ) :
    constantEmbedding R (plainSymbol R L m) = unscaledSymbol R L m := by
  have hc (c : R) (z : Fock (LaurentPolynomial R)) :
      LaurentPolynomial.C c • z = c • z := by
    simpa only [LaurentPolynomial.C_eq_algebraMap] using
      IsScalarTower.algebraMap_smul (LaurentPolynomial R) c z
  simp only [plainSymbol, unscaledSymbol, TwoColour.createVector_left,
    TwoColour.createVector_right, map_add, map_sum, map_smul,
    constantEmbedding_left, constantEmbedding_right, hc]

theorem constantKernelWord_coefficient (L : ℕ) (A : List ℕ) (I J : Finset ℕ) :
    (colourBasis (LaurentPolynomial R)).repr
        ((A.map (unscaledSymbol R L)).prod * TwoColour.kernel (LaurentPolynomial R) L)
        (colourIndex I J) =
      LaurentPolynomial.C
        ((colourBasis R).repr ((A.map (plainSymbol R L)).prod * TwoColour.kernel R L)
          (colourIndex I J)) := by
  have he : (A.map (unscaledSymbol R L)).prod * TwoColour.kernel (LaurentPolynomial R) L =
      constantEmbedding R ((A.map (plainSymbol R L)).prod * TwoColour.kernel R L) := by
    simp only [map_mul, map_list_prod, List.map_map, Function.comp_def,
      constantEmbedding_plainSymbol, constantEmbedding_kernel]
  rw [he, constantEmbedding_coefficient]

theorem plainProduct_kernel (L : ℕ) (A : Index L) :
    kernel R L (Pi.single A 1) =
      (A.val.sort.map (plainSymbol R L)).prod * TwoColour.kernel R L := by
  rw [kernel, realize_single, one_smul, substitution_basis]
  congr 1
  unfold TwoColour.colouredProduct sourceWord
  rw [List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro m hm
  rfl

theorem wordWeight_eq_natSum (A : List ℕ) :
    wordWeight A = ((A.map fun m : ℕ => 2 * m + 1).sum : ℤ) := by
  induction A with
  | nil => simp [wordWeight]
  | cons m A ih =>
    simp only [wordWeight_cons, List.map_cons, List.sum_cons, Nat.cast_add,
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, ih]

theorem wordWeight_sort (I : Finset ℕ) : wordWeight I.sort = (doubledEnergy I : ℤ) := by
  rw [wordWeight_eq_natSum]
  apply congrArg (fun n : ℕ => (n : ℤ))
  simpa only [Finset.sort_toFinset, doubledEnergy] using
    (List.sum_toFinset (fun m : ℕ => 2 * m + 1) (I.sort_nodup (· ≤ ·))).symm

theorem scaledMatrix_eq_monomial (L : ℕ) (A I J : Index L) :
    scaledMatrix R L A I J =
      LaurentPolynomial.C (matrix R L (Pi.single A 1) I J) *
        LaurentPolynomial.T (R := R)
          ((doubledEnergy I.val : ℤ) - doubledEnergy J.val - doubledEnergy A.val) := by
  rw [scaledMatrix, scaledKernelWord_coefficient, wordWeight_sort, ← plainProduct_kernel]
  simp only [matrix, map_mul, map_intCast, mul_assoc]

theorem unscaledMatrix_eq_constant (L : ℕ) (A I J : Index L) :
    (dualSign J.val : LaurentPolynomial R) *
        (colourBasis (LaurentPolynomial R)).repr
          ((A.val.sort.map (unscaledSymbol R L)).prod * TwoColour.kernel (LaurentPolynomial R) L)
          (colourIndex I.val J.val) =
      LaurentPolynomial.C (matrix R L (Pi.single A 1) I J) := by
  rw [constantKernelWord_coefficient, ← plainProduct_kernel]
  simp only [matrix, map_mul, map_intCast]

end Lemmata.FockCircuits.FiniteIdentity
end
end

section
-- module Solutions.OAIQ684.FockCircuits_MatchingResidue
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
attribute [-simp] _root_.Lemmata.FockCircuits.FiniteIdentity.colourBasis_empty _root_.Lemmata.FockCircuits.FiniteIdentity.finiteVector_apply _root_.Lemmata.FockCircuits.FiniteIdentity.kernel_add _root_.Lemmata.FockCircuits.FiniteIdentity.kernel_smul _root_.Lemmata.FockCircuits.FiniteIdentity.leftInclusion_generator _root_.Lemmata.FockCircuits.FiniteIdentity.leftInclusion_ι _root_.Lemmata.FockCircuits.FiniteIdentity.leftParticle_single _root_.Lemmata.FockCircuits.FiniteIdentity.realize_single _root_.Lemmata.FockCircuits.FiniteIdentity.rightParticle_leftVector _root_.Lemmata.FockCircuits.FiniteIdentity.rightParticle_rightVector _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_kernel _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_left _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_right _root_.Lemmata.FockCircuits.FiniteIdentity.substitution_single _root_.Lemmata.FockCircuits.TwoColour.kernel_succ _root_.Lemmata.FockCircuits.TwoColour.kernel_zero _root_.Lemmata.FockCircuits.TwoColour.right_mul_factor _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

section

set_option autoImplicit false

open scoped BigOperators TensorProduct

namespace Lemmata.FockCircuits.Matching

section ExteriorBaseChange

variable (R M A : Type*) [CommRing R] [AddCommGroup M] [Module R M] [CommRing A] [Algebra R A]

theorem exteriorBaseChange_symm_apply (a : A) (m : M) :
    (exteriorBaseChange R M A).symm (ExteriorAlgebra.ι A (a ⊗ₜ[R] m)) =
      a ⊗ₜ[R] ExteriorAlgebra.ι R m := by
  exact exteriorBaseChangeHom_ι R M A a m

end ExteriorBaseChange

variable (R : Type*) [CommRing R]

theorem poleSelector_monomial (s c : R) (d j : ℕ) :
    poleSelector R s d (Polynomial.monomial j c) =
      if j ≤ d then s ^ (d - j) * c else 0 := by
  classical
  simp [poleSelector, Polynomial.lcoeff_apply, Polynomial.coeff_monomial,
    Finset.mem_range, Nat.lt_succ_iff, smul_eq_mul]

variable {α : Type*}

theorem sourceNormalMap_word (x : α → OneParticle R × OneParticle R) (A : List α) :
    sourceNormalMap R x (word R (fun i => Finsupp.single i 1) A) =
      Fock.normalList R (A.map x) := by
  change Fock.normalSymbol R
    (ExteriorAlgebra.map (Finsupp.linearCombination R x)
      (word R (fun i => Finsupp.single i 1) A)) = _
  have he : ExteriorAlgebra.map (Finsupp.linearCombination R x)
      (word R (fun i => Finsupp.single i 1) A) =
      ((A.map x).map (ExteriorAlgebra.ι R)).prod := by
    unfold word
    simp only [map_list_prod, List.map_map, Function.comp_def,
      ExteriorAlgebra.map_apply_ι, Finsupp.linearCombination_single, one_smul]
  rw [he, Fock.normalSymbol_word]

theorem baseChange_generator (i : α) :
    (exteriorBaseChange R (α →₀ R) (Polynomial R)).symm
        (ExteriorAlgebra.ι (Polynomial R) (extendedSource R i)) =
      (1 : Polynomial R) ⊗ₜ[R] ExteriorAlgebra.ι R (Finsupp.single i 1) := by
  simpa only [extendedSource] using
    exteriorBaseChange_symm_apply R (α →₀ R) (Polynomial R)
      (1 : Polynomial R) (Finsupp.single i 1)

theorem baseChange_word (A : List α) :
    (exteriorBaseChange R (α →₀ R) (Polynomial R)).symm
        (word (Polynomial R) (extendedSource R) A) =
      (1 : Polynomial R) ⊗ₜ[R] word R (fun i => Finsupp.single i 1) A := by
  induction A with
  | nil => simp [Algebra.TensorProduct.one_def]
  | cons a A ih =>
    rw [word_cons, map_mul, baseChange_generator, ih,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, word_cons]

theorem residueMap_smul_word (s : R) (d : ℕ)
    (x : α → OneParticle R × OneParticle R) (p : Polynomial R) (A : List α) :
    residueMap R s d x (p • word (Polynomial R) (extendedSource R) A) =
      poleSelector R s d p • Fock.normalList R (A.map x) := by
  unfold residueMap
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    AlgEquiv.toLinearMap_apply, map_smul, baseChange_word,
    TensorProduct.smul_tmul', smul_eq_mul, mul_one, TensorProduct.map_tmul,
    sourceNormalMap_word]
  rfl

theorem commonForm_isAlt (γ : ℕ → ℕ → R) : (commonForm R γ).IsAlt :=
  alternatingPart_isAlt (Polynomial R) _

theorem commonForm_apply (γ : ℕ → ℕ → R) (i j : ℕ ⊕ ℕ) :
    commonForm R γ (extendedSource R i) (extendedSource R j) =
      Polynomial.monomial (crossPole i j) (crossGamma R γ i j) := by
  simp only [commonForm, alternatingPart_apply, sourceForm_apply]
  cases i <;> cases j <;>
    simp [forwardPolynomial, crossGamma, crossPole, Nat.add_comm]

theorem prod_monomials {β : Type*} (P : List β) (p : β → ℕ) (c : β → R) :
    (P.map fun x => Polynomial.monomial (p x) (c x)).prod =
      Polynomial.monomial (P.map p).sum (P.map c).prod := by
  induction P with
  | nil => simp
  | cons x P ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ih,
      Polynomial.monomial_mul_monomial]

theorem coefficient_monomial (γ : α → α → R) (p : α → α → ℕ) (t : Term α) :
    coefficient (Polynomial R) (fun i j => Polynomial.monomial (p i j) (γ i j)) t =
      Polynomial.monomial (t.pairs.map fun q => p q.1 q.2).sum (coefficient R γ t) := by
  have hs : (t.sign : Polynomial R) = Polynomial.C (t.sign : R) := by simp
  unfold coefficient
  rw [hs, prod_monomials, ← Polynomial.monomial_zero_left,
    Polynomial.monomial_mul_monomial, zero_add]

theorem selected_coefficient (s : R) (d : ℕ) (γ : α → α → R)
    (p : α → α → ℕ) (t : Term α) :
    poleSelector R s d
        (coefficient (Polynomial R) (fun i j => Polynomial.monomial (p i j) (γ i j)) t) =
      if (t.pairs.map fun q => p q.1 q.2).sum ≤ d then
        s ^ (d - (t.pairs.map fun q => p q.1 q.2).sum) * coefficient R γ t else 0 := by
  rw [coefficient_monomial, poleSelector_monomial]

theorem residueMap_exteriorEvaluate (s : R) (d : ℕ)
    (x : α → OneParticle R × OneParticle R) (κ : α → α → Polynomial R)
    (T : List (Term α)) :
    residueMap R s d x (exteriorEvaluate (Polynomial R) κ (extendedSource R) T) =
      (T.map fun t => poleSelector R s d (coefficient (Polynomial R) κ t) •
        Fock.normalList R (t.remaining.map x)).sum := by
  simp only [exteriorEvaluate, map_list_sum, List.map_map, Function.comp_def,
    residueMap_smul_word]

theorem residueMap_selectedEvaluate (s : R) (d : ℕ)
    (x : α → OneParticle R × OneParticle R) (γ : α → α → R) (p : α → α → ℕ)
    (T : List (Term α)) :
    residueMap R s d x
        (exteriorEvaluate (Polynomial R)
          (fun i j => Polynomial.monomial (p i j) (γ i j)) (extendedSource R) T) =
      selectedEvaluate R s d γ p x T := by
  rw [residueMap_exteriorEvaluate]
  simp only [selectedEvaluate, selected_coefficient]

theorem selected_matching_exchange (s : R) (d : ℕ) (γ : ℕ → ℕ → R)
    (x : (ℕ ⊕ ℕ) → OneParticle R × OneParticle R) (A C : List ℕ) :
    selectedEvaluate R s d (crossGamma R γ) crossPole x
        (terms (A.map Sum.inl) (C.map Sum.inr)) =
      ((-1 : ℤˣ) ^ (A.length * C.length)) •
        selectedEvaluate R s d (crossGamma R γ) crossPole x
          (terms (C.map Sum.inr) (A.map Sum.inl)) := by
  have hAA : ∀ a ∈ A.map Sum.inl, ∀ b ∈ A.map Sum.inl,
      commonForm R γ (extendedSource R a) (extendedSource R b) = 0 := by
    intro a ha b hb
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
    rw [commonForm_apply]
    simp [crossGamma]
  have hCC : ∀ a ∈ C.map Sum.inr, ∀ b ∈ C.map Sum.inr,
      commonForm R γ (extendedSource R a) (extendedSource R b) = 0 := by
    intro a ha b hb
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
    rw [commonForm_apply]
    simp [crossGamma]
  have he := exterior_matching_exchange (Polynomial R) (commonForm R γ)
    (commonForm_isAlt R γ) (extendedSource R) (A.map Sum.inl) (C.map Sum.inr) hAA hCC
  have h := congrArg (residueMap R s d x) he
  simpa only [commonForm_apply, residueMap_selectedEvaluate, List.length_map,
    Units.smul_def, map_zsmul] using h

end Lemmata.FockCircuits.Matching
end
end

section
-- module Solutions.OAIQ684.FockCircuits_SignedKernel
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
attribute [-simp] _root_.Lemmata.FockCircuits.FiniteIdentity.rightParticle_leftVector _root_.Lemmata.FockCircuits.FiniteIdentity.rightParticle_rightVector _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_kernel _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_left _root_.Lemmata.FockCircuits.FiniteIdentity.rightProjection_right _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

section

set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits.FiniteIdentity

theorem orientPair_pole (p : SourceIndex × SourceIndex) :
    (orientPair p).1 + (orientPair p).2 + 1 = derivative p.1 + derivative p.2 + 1 := by
  rcases p with ⟨i, j⟩
  cases i <;> cases j <;> simp [orientPair, derivative, Nat.add_comm]

theorem orientPair_left (p : SourceIndex × SourceIndex) (hp : IsCrossPair p) :
    2 * (orientPair p).1 + 1 = leftSourceWeight p.1 + leftSourceWeight p.2 := by
  rcases hp with ⟨m, n, rfl⟩ | ⟨m, n, rfl⟩ <;>
    simp [orientPair, derivative, leftSourceWeight]

theorem orientPair_right (p : SourceIndex × SourceIndex) (hp : IsCrossPair p) :
    2 * (orientPair p).2 + 1 = rightSourceWeight p.1 + rightSourceWeight p.2 := by
  rcases hp with ⟨m, n, rfl⟩ | ⟨m, n, rfl⟩ <;>
    simp [orientPair, derivative, rightSourceWeight]

theorem orientedPairs_pole (t : Matching.Term SourceIndex) :
    poleSum (orientedPairs t) = Matching.pole derivative t := by
  simp only [poleSum, orientedPairs, Matching.pole, List.map_map, Function.comp_def,
    orientPair_pole]

theorem orientedPairs_left (t : Matching.Term SourceIndex)
    (ht : ∀ p ∈ t.pairs, IsCrossPair p) :
    pairedLeftWeight (orientedPairs t) =
      (t.pairs.map fun p => leftSourceWeight p.1 + leftSourceWeight p.2).sum := by
  simp only [pairedLeftWeight, orientedPairs, List.map_map, Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  exact fun p hp => orientPair_left p (ht p hp)

theorem orientedPairs_right (t : Matching.Term SourceIndex)
    (ht : ∀ p ∈ t.pairs, IsCrossPair p) :
    pairedRightWeight (orientedPairs t) =
      (t.pairs.map fun p => rightSourceWeight p.1 + rightSourceWeight p.2).sum := by
  simp only [pairedRightWeight, orientedPairs, List.map_map, Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  exact fun p hp => orientPair_right p (ht p hp)

theorem forward_pairs_cross {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (A.map Sum.inl) (B.map Sum.inr)) :
    ∀ p ∈ t.pairs, IsCrossPair p := by
  intro p hp
  have hs := Matching.pair_mem_sources ht hp
  obtain ⟨m, hm, he⟩ := List.mem_map.mp hs.1
  obtain ⟨n, hn, hf⟩ := List.mem_map.mp hs.2
  left
  refine ⟨m, n, ?_⟩
  exact Prod.ext he.symm hf.symm

theorem reverse_pairs_cross {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (B.map Sum.inr) (A.map Sum.inl)) :
    ∀ p ∈ t.pairs, IsCrossPair p := by
  intro p hp
  have hs := Matching.pair_mem_sources ht hp
  obtain ⟨n, hn, he⟩ := List.mem_map.mp hs.1
  obtain ⟨m, hm, hf⟩ := List.mem_map.mp hs.2
  right
  refine ⟨m, n, ?_⟩
  exact Prod.ext he.symm hf.symm

theorem forward_left_conservation {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (A.map Sum.inl) (B.map Sum.inr)) :
    (t.remaining.map leftSourceWeight).sum + pairedLeftWeight (orientedPairs t) = sourceEnergy A := by
  have h := Matching.term_weight_conservation leftSourceWeight ht
  rw [← orientedPairs_left t (forward_pairs_cross ht)] at h
  simpa [sourceEnergy, Matching.weight, List.map_map, Function.comp_def, leftSourceWeight] using h

theorem forward_right_conservation {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (A.map Sum.inl) (B.map Sum.inr)) :
    (t.remaining.map rightSourceWeight).sum + pairedRightWeight (orientedPairs t) = sourceEnergy B := by
  have h := Matching.term_weight_conservation rightSourceWeight ht
  rw [← orientedPairs_right t (forward_pairs_cross ht)] at h
  simpa [sourceEnergy, Matching.weight, List.map_map, Function.comp_def, rightSourceWeight] using h

theorem reverse_left_conservation {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (B.map Sum.inr) (A.map Sum.inl)) :
    (t.remaining.map leftSourceWeight).sum + pairedLeftWeight (orientedPairs t) = sourceEnergy A := by
  have h := Matching.term_weight_conservation leftSourceWeight ht
  rw [← orientedPairs_left t (reverse_pairs_cross ht)] at h
  simpa [sourceEnergy, Matching.weight, List.map_map, Function.comp_def, leftSourceWeight] using h

theorem reverse_right_conservation {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (B.map Sum.inr) (A.map Sum.inl)) :
    (t.remaining.map rightSourceWeight).sum + pairedRightWeight (orientedPairs t) = sourceEnergy B := by
  have h := Matching.term_weight_conservation rightSourceWeight ht
  rw [← orientedPairs_right t (reverse_pairs_cross ht)] at h
  simpa [sourceEnergy, Matching.weight, List.map_map, Function.comp_def, rightSourceWeight] using h

theorem sourceWeight_sum (A : List SourceIndex) :
    (A.map sourceWeight).sum = ((A.map leftSourceWeight).sum : ℤ) := by
  induction A with
  | nil => simp
  | cons i A ih =>
    cases i <;> simp [sourceWeight, leftSourceWeight, ih, Nat.cast_add,
      Nat.cast_mul, Nat.cast_one]

theorem forward_unmatched_weight {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (A.map Sum.inl) (B.map Sum.inr)) :
    (t.remaining.map sourceWeight).sum =
      ((sourceEnergy A - pairedLeftWeight (orientedPairs t) : ℕ) : ℤ) := by
  rw [sourceWeight_sum]
  have h := forward_left_conservation ht
  have he : (t.remaining.map leftSourceWeight).sum =
      sourceEnergy A - pairedLeftWeight (orientedPairs t) := by omega
  rw [he]

theorem reverse_unmatched_weight {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (B.map Sum.inr) (A.map Sum.inl)) :
    (t.remaining.map sourceWeight).sum =
      ((sourceEnergy A - pairedLeftWeight (orientedPairs t) : ℕ) : ℤ) := by
  rw [sourceWeight_sum]
  have h := reverse_left_conservation ht
  have he : (t.remaining.map leftSourceWeight).sum =
      sourceEnergy A - pairedLeftWeight (orientedPairs t) := by omega
  rw [he]

theorem sourceEnergy_mod_two (A : List ℕ) : sourceEnergy A % 2 = A.length % 2 := by
  induction A with
  | nil => simp
  | cons m A ih =>
    rw [sourceEnergy_cons, List.length_cons]
    omega

theorem weight_derivative_left (A : List ℕ) :
    Matching.weight derivative (A.map Sum.inl) = sourceEnergy A := by
  simp [Matching.weight, sourceEnergy, List.map_map, Function.comp_def, derivative]

theorem weight_derivative_right (A : List ℕ) :
    Matching.weight derivative (A.map Sum.inr) = sourceEnergy A := by
  simp [Matching.weight, sourceEnergy, List.map_map, Function.comp_def, derivative]

theorem forward_partial_pole {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (A.map Sum.inl) (B.map Sum.inr))
    (hne : t.remaining ≠ []) (d : ℕ) (hdegree : 2 * d + 2 = sourceEnergy A + sourceEnergy B) :
    poleSum (orientedPairs t) ≤ d := by
  have hparity : Even ((A.map (Sum.inl : ℕ → SourceIndex)).length +
      (B.map (Sum.inr : ℕ → SourceIndex)).length) := by
    rw [Nat.even_iff]
    simp only [List.length_map]
    have hA := sourceEnergy_mod_two A
    have hB := sourceEnergy_mod_two B
    omega
  have h := Matching.incomplete_pole_bound derivative ht hparity hne
  rw [weight_derivative_left, weight_derivative_right, ← orientedPairs_pole] at h
  omega

theorem reverse_partial_pole {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (B.map Sum.inr) (A.map Sum.inl))
    (hne : t.remaining ≠ []) (d : ℕ) (hdegree : 2 * d + 2 = sourceEnergy A + sourceEnergy B) :
    poleSum (orientedPairs t) ≤ d := by
  have hparity : Even ((B.map (Sum.inr : ℕ → SourceIndex)).length +
      (A.map (Sum.inl : ℕ → SourceIndex)).length) := by
    rw [Nat.even_iff]
    simp only [List.length_map]
    have hA := sourceEnergy_mod_two A
    have hB := sourceEnergy_mod_two B
    omega
  have h := Matching.incomplete_pole_bound derivative ht hparity hne
  rw [weight_derivative_right, weight_derivative_left, ← orientedPairs_pole] at h
  omega

theorem forward_full_pole {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (A.map Sum.inl) (B.map Sum.inr))
    (hempty : t.remaining = []) (d : ℕ) (hdegree : 2 * d + 2 = sourceEnergy A + sourceEnergy B) :
    poleSum (orientedPairs t) = d + 1 := by
  have h := Matching.term_energy derivative ht
  rw [hempty, Matching.weight_nil, weight_derivative_left, weight_derivative_right,
    ← orientedPairs_pole] at h
  omega

theorem reverse_full_pole {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (B.map Sum.inr) (A.map Sum.inl))
    (hempty : t.remaining = []) (d : ℕ) (hdegree : 2 * d + 2 = sourceEnergy A + sourceEnergy B) :
    poleSum (orientedPairs t) = d + 1 := by
  have h := Matching.term_energy derivative ht
  rw [hempty, Matching.weight_nil, weight_derivative_right, weight_derivative_left,
    ← orientedPairs_pole] at h
  omega

variable (R : Type*) [CommRing R]

theorem forward_partial_coefficient_bounds (L : ℕ) {A B : List ℕ}
    {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (A.map Sum.inl) (B.map Sum.inr))
    (I J : Finset ℕ) (hIJ : doubledEnergy I = doubledEnergy J) :
    UpperBound R (normalCoefficient R L t.remaining I J)
        ((doubledEnergy I : ℤ) -
          (sourceEnergy A - pairedLeftWeight (orientedPairs t) : ℕ)) ∧
      LowerBound R (normalCoefficient R L t.remaining I J)
        (-(doubledEnergy I : ℤ) -
          (sourceEnergy A - pairedLeftWeight (orientedPairs t) : ℕ)) := by
  have h := normal_remainder_coefficient_bounds R L t.remaining I J
  dsimp only at h
  rw [forward_unmatched_weight ht, ← hIJ] at h
  exact h

theorem reverse_partial_coefficient_bounds (L : ℕ) {A B : List ℕ}
    {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (B.map Sum.inr) (A.map Sum.inl))
    (I J : Finset ℕ) (hIJ : doubledEnergy I = doubledEnergy J) :
    UpperBound R (normalCoefficient R L t.remaining I J)
        ((doubledEnergy I : ℤ) -
          (sourceEnergy A - pairedLeftWeight (orientedPairs t) : ℕ)) ∧
      LowerBound R (normalCoefficient R L t.remaining I J)
        (-(doubledEnergy I : ℤ) -
          (sourceEnergy A - pairedLeftWeight (orientedPairs t) : ℕ)) := by
  have h := normal_remainder_coefficient_bounds R L t.remaining I J
  dsimp only at h
  rw [reverse_unmatched_weight ht, ← hIJ] at h
  exact h

theorem coordinateDual_leftVectors (L : ℕ) (a b : Fin L → R) :
    Fock.coordinateDual R (TwoColour.leftVector R L a) (TwoColour.leftVector R L b) =
      ∑ i, a i * b i := by
  change Fock.coordinateDual R (∑ i : Fin L, a i • Finsupp.single (2 * (i : ℕ)) (1 : R))
    (TwoColour.leftVector R L b) = _
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Fock.coordinateDual_single, one_mul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← leftParticle_finiteVector, leftParticle_even, finiteVector_apply]

theorem normalSource_forward (L m n : ℕ) :
    Fock.coordinateDual (LaurentPolynomial R) (normalSource R L (Sum.inl m)).2
        (normalSource R L (Sum.inr n)).1 = forwardTail R 0 L m n := by
  rw [normalSource, normalSource, coordinateDual_leftVectors]
  change (∑ k : Fin L, scaledNegative R m k *
      LaurentPolynomial.C (positiveCoefficient n k : R)) = forwardTail R 0 L m n
  rw [Fin.sum_univ_eq_sum_range
    (fun k : ℕ => scaledNegative R m k * LaurentPolynomial.C (positiveCoefficient n k : R)) L]
  simp only [forwardTail, Nat.Ico_zero_eq_range]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [scaledNegative, forwardMonomial, Int.cast_mul, map_mul]
  ring

theorem normalSource_reverse (L m n : ℕ) :
    Fock.coordinateDual (LaurentPolynomial R) (normalSource R L (Sum.inr n)).2
        (normalSource R L (Sum.inl m)).1 = reverseTail R 0 L m n := by
  rw [normalSource, normalSource, coordinateDual_leftVectors]
  change (∑ k : Fin L, LaurentPolynomial.C (negativeCoefficient n k : R) *
      scaledPositive R m k) = reverseTail R 0 L m n
  rw [Fin.sum_univ_eq_sum_range
    (fun k : ℕ => LaurentPolynomial.C (negativeCoefficient n k : R) * scaledPositive R m k) L]
  simp only [reverseTail, Nat.Ico_zero_eq_range]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [scaledPositive, reverseMonomial, Int.cast_mul, map_mul]
  ring

theorem normalSource_list (L : ℕ) (A : List SourceIndex) :
    A.map (normalSource R L) =
      TwoColour.colouredList (LaurentPolynomial R) L (A.map (sourceCoefficients R L)) := by
  simp only [TwoColour.colouredList, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro i hi
  rfl

theorem forward_matching_coefficient (L : ℕ) {A B : List ℕ}
    {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (A.map Sum.inl) (B.map Sum.inr)) :
    Matching.coefficient (LaurentPolynomial R)
        (fun i j => Fock.coordinateDual (LaurentPolynomial R)
          (normalSource R L i).2 (normalSource R L j).1) t =
      LaurentPolynomial.C (t.sign : R) *
        ((orientedPairs t).map fun p => forwardTail R 0 L p.1 p.2).prod := by
  unfold Matching.coefficient
  have hs : (t.sign : LaurentPolynomial R) = LaurentPolynomial.C (t.sign : R) := by simp
  rw [hs]
  congr 1
  unfold orientedPairs
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  have h := Matching.pair_mem_sources ht hp
  obtain ⟨m, hm, hi⟩ := List.mem_map.mp h.1
  obtain ⟨n, hn, hj⟩ := List.mem_map.mp h.2
  simp only [Function.comp_apply]
  have hp' : p = (Sum.inl m, Sum.inr n) := Prod.ext hi.symm hj.symm
  rw [hp']
  simpa [orientPair, derivative] using normalSource_forward R L m n

theorem reverse_matching_coefficient (L : ℕ) {A B : List ℕ}
    {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (B.map Sum.inr) (A.map Sum.inl)) :
    Matching.coefficient (LaurentPolynomial R)
        (fun i j => Fock.coordinateDual (LaurentPolynomial R)
          (normalSource R L i).2 (normalSource R L j).1) t =
      LaurentPolynomial.C (t.sign : R) *
        ((orientedPairs t).map fun p => reverseTail R 0 L p.1 p.2).prod := by
  unfold Matching.coefficient
  have hs : (t.sign : LaurentPolynomial R) = LaurentPolynomial.C (t.sign : R) := by simp
  rw [hs]
  congr 1
  unfold orientedPairs
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  have h := Matching.pair_mem_sources ht hp
  obtain ⟨n, hn, hi⟩ := List.mem_map.mp h.1
  obtain ⟨m, hm, hj⟩ := List.mem_map.mp h.2
  simp only [Function.comp_apply]
  have hp' : p = (Sum.inr n, Sum.inl m) := Prod.ext hi.symm hj.symm
  rw [hp']
  simpa [orientPair, derivative] using normalSource_reverse R L m n

theorem forward_term_replacement (L : ℕ) {A B : List ℕ}
    {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (A.map Sum.inl) (B.map Sum.inr)) (hne : t.remaining ≠ [])
    (d : ℕ) (hdegree : 2 * d + 2 = sourceEnergy A + sourceEnergy B)
    (hw : sourceEnergy A ≤ sourceEnergy B) (I J : Finset ℕ)
    (hIJ : doubledEnergy I = doubledEnergy J)
    (hcut : doubledEnergy I + sourceEnergy B ≤ 2 * L) :
    (((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
        ((orientedPairs t).map fun p => forwardTail R 0 L p.1 p.2).prod *
        normalCoefficient R L t.remaining I J).coeff 0 =
      ((LaurentPolynomial.T (R := R) 2 - 1) ^ (d - poleSum (orientedPairs t)) *
        ((orientedPairs t).map (pairConstant R)).prod *
        normalCoefficient R L t.remaining I J).coeff 0) := by
  have hleft := forward_left_conservation ht
  have hright := forward_right_conservation ht
  have hv := forward_partial_coefficient_bounds R L ht I J hIJ
  exact (cutoff_partial_replacements R L (doubledEnergy I) (sourceEnergy B)
    (sourceEnergy A) d (orientedPairs t) (forward_partial_pole ht hne d hdegree)
    (by omega) (by omega) (by omega) hw hcut _ hv.1 hv.2).1

theorem reverse_term_replacement (L : ℕ) {A B : List ℕ}
    {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (B.map Sum.inr) (A.map Sum.inl)) (hne : t.remaining ≠ [])
    (d : ℕ) (hdegree : 2 * d + 2 = sourceEnergy A + sourceEnergy B)
    (hw : sourceEnergy A ≤ sourceEnergy B) (I J : Finset ℕ)
    (hIJ : doubledEnergy I = doubledEnergy J)
    (hcut : doubledEnergy I + sourceEnergy B ≤ 2 * L) :
    (((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
        ((orientedPairs t).map fun p => reverseTail R 0 L p.1 p.2).prod *
        normalCoefficient R L t.remaining I J).coeff 0 =
      ((LaurentPolynomial.T (R := R) 2 - 1) ^ (d - poleSum (orientedPairs t)) *
        ((orientedPairs t).map fun p => -pairConstant R p).prod *
        normalCoefficient R L t.remaining I J).coeff 0) := by
  have hleft := reverse_left_conservation ht
  have hright := reverse_right_conservation ht
  have hv := reverse_partial_coefficient_bounds R L ht I J hIJ
  exact (cutoff_partial_replacements R L (doubledEnergy I) (sourceEnergy B)
    (sourceEnergy A) d (orientedPairs t) (reverse_partial_pole ht hne d hdegree)
    (by omega) (by omega) (by omega) hw hcut _ hv.1 hv.2).2

theorem matrix_single_vacuum (L : ℕ) (A B : Index L) :
    matrix R L (Pi.single A 1) ⟨∅, by simp⟩ B =
      Fock.augmentation R
        (Fock.normalList R (plainList R L (sourceWord R L A)) (Fock.basis R B.val)) := by
  rw [matrix_single_eq_normalList, one_mul, Fock.augmentation_eq_basis_empty]

theorem constantTerm_C_mul (c : R) (p : LaurentPolynomial R) :
    (LaurentPolynomial.C c * p).coeff 0 = c * p.coeff 0 := by
  simp only [← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.coeff_single_mul_apply,
    neg_zero, zero_add]

theorem normalCoefficient_nil (L : ℕ) (I J : Finset ℕ) :
    normalCoefficient R L [] I J =
      LaurentPolynomial.C ((colourBasis R).repr (TwoColour.kernel R L) (colourIndex I J)) := by
  simp only [normalCoefficient, List.map_nil, TwoColour.colouredList,
    Fock.normalList_nil, LinearMap.id_coe, id_eq, kernel_diagonal_coefficient]
  by_cases hIJ : I = J
  · subst J
    by_cases hI : I ⊆ Finset.range L <;> simp [hI]
  · simp [hIJ]

theorem full_forward_term_zero (L : ℕ) {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (A.map Sum.inl) (B.map Sum.inr)) (hempty : t.remaining = [])
    (d : ℕ) (hdegree : 2 * d + 2 = sourceEnergy A + sourceEnergy B) (I J : Finset ℕ) :
    ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
        Matching.coefficient (LaurentPolynomial R)
          (fun i j => Fock.coordinateDual (LaurentPolynomial R)
            (normalSource R L i).2 (normalSource R L j).1) t *
        normalCoefficient R L t.remaining I J).coeff 0 = 0 := by
  rw [forward_matching_coefficient R L ht, hempty, normalCoefficient_nil]
  have hpoly : (LaurentPolynomial.T (R := R) 2 - 1) ^ d *
      (LaurentPolynomial.C (t.sign : R) *
        ((orientedPairs t).map fun p => forwardTail R 0 L p.1 p.2).prod) *
      LaurentPolynomial.C ((colourBasis R).repr (TwoColour.kernel R L) (colourIndex I J)) =
      LaurentPolynomial.C
        ((t.sign : R) * (colourBasis R).repr (TwoColour.kernel R L) (colourIndex I J)) *
        ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
          ((orientedPairs t).map fun p => forwardTail R 0 L p.1 p.2).prod) := by
    rw [map_mul]
    ring
  rw [hpoly, constantTerm_C_mul,
    full_forward_constantTerm R L (orientedPairs t) d (forward_full_pole ht hempty d hdegree),
    mul_zero]

theorem full_reverse_term_value (L : ℕ) {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (B.map Sum.inr) (A.map Sum.inl)) (hempty : t.remaining = [])
    (d : ℕ) (hw : sourceEnergy A ≤ sourceEnergy B) (I J : Finset ℕ)
    (hcut : doubledEnergy I + sourceEnergy B ≤ 2 * L) :
    ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
        Matching.coefficient (LaurentPolynomial R)
          (fun i j => Fock.coordinateDual (LaurentPolynomial R)
            (normalSource R L i).2 (normalSource R L j).1) t *
        normalCoefficient R L t.remaining I J).coeff 0 =
      ((t.sign : R) * (colourBasis R).repr (TwoColour.kernel R L) (colourIndex I J)) *
        ((-1 : R) ^ d *
          ((orientedPairs t).map fun p => (Fock.contractionCoefficient p.2 p.1 : R)).prod) := by
  have hleft := reverse_left_conservation ht
  have hP : ∀ p ∈ orientedPairs t, p.1 < L := by
    intro p hp
    have h := pairedLeftWeight_mem hp
    omega
  rw [reverse_matching_coefficient R L ht, hempty, normalCoefficient_nil]
  have hpoly : (LaurentPolynomial.T (R := R) 2 - 1) ^ d *
      (LaurentPolynomial.C (t.sign : R) *
        ((orientedPairs t).map fun p => reverseTail R 0 L p.1 p.2).prod) *
      LaurentPolynomial.C ((colourBasis R).repr (TwoColour.kernel R L) (colourIndex I J)) =
      LaurentPolynomial.C
        ((t.sign : R) * (colourBasis R).repr (TwoColour.kernel R L) (colourIndex I J)) *
        ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
          ((orientedPairs t).map fun p => reverseTail R 0 L p.1 p.2).prod) := by
    rw [map_mul]
    ring
  rw [hpoly, constantTerm_C_mul, full_reverse_constantTerm R L (orientedPairs t) d hP]

theorem kernelEntry_normalList (L : ℕ) (A : List SourceIndex) (I J : Finset ℕ) :
    kernelEntry R L I J (Fock.normalList (LaurentPolynomial R) (A.map (normalSource R L))) =
      normalCoefficient R L A I J := by
  change (colourBasis (LaurentPolynomial R)).repr
    (Fock.normalList (LaurentPolynomial R) (A.map (normalSource R L))
      (TwoColour.kernel (LaurentPolynomial R) L)) (colourIndex I J) = _
  rw [normalSource_list]
  rfl

theorem crossPole_sum (t : Matching.Term SourceIndex) :
    (t.pairs.map fun p => Matching.crossPole p.1 p.2).sum = poleSum (orientedPairs t) := by
  rw [orientedPairs_pole]
  rfl

theorem kernelEntry_selectedEvaluate (L d : ℕ) (T : List (Matching.Term SourceIndex))
    (I J : Finset ℕ) :
    kernelEntry R L I J
        (Matching.selectedEvaluate (LaurentPolynomial R)
          (LaurentPolynomial.T (R := R) 2 - 1) d
          (Matching.crossGamma (LaurentPolynomial R)
            (fun m n => (Fock.contractionCoefficient m n : LaurentPolynomial R)))
          Matching.crossPole (normalSource R L) T) =
      (T.map fun t => commonTerm R L d t I J).sum := by
  simp only [Matching.selectedEvaluate, map_list_sum, List.map_map, Function.comp_def,
    map_smul, kernelEntry_normalList, crossPole_sum, commonTerm, smul_eq_mul]

theorem common_sum_exchange (L d : ℕ) (A B : List ℕ) (I J : Finset ℕ) :
    ((Matching.terms (A.map Sum.inl) (B.map Sum.inr)).map
      fun t => commonTerm R L d t I J).sum =
      ((-1 : ℤˣ) ^ (A.length * B.length)) •
        ((Matching.terms (B.map Sum.inr) (A.map Sum.inl)).map
          fun t => commonTerm R L d t I J).sum := by
  have h := Matching.selected_matching_exchange (LaurentPolynomial R)
    (LaurentPolynomial.T (R := R) 2 - 1) d
    (fun m n => (Fock.contractionCoefficient m n : LaurentPolynomial R))
    (normalSource R L) A B
  have he := congrArg (kernelEntry R L I J) h
  simpa only [Units.smul_def, map_zsmul, kernelEntry_selectedEvaluate] using he

theorem forward_common_coefficient {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (A.map Sum.inl) (B.map Sum.inr)) :
    Matching.coefficient (LaurentPolynomial R)
        (Matching.crossGamma (LaurentPolynomial R)
          (fun m n => (Fock.contractionCoefficient m n : LaurentPolynomial R))) t =
      LaurentPolynomial.C (t.sign : R) * ((orientedPairs t).map (pairConstant R)).prod := by
  unfold Matching.coefficient
  have hs : (t.sign : LaurentPolynomial R) = LaurentPolynomial.C (t.sign : R) := by simp
  rw [hs]
  congr 1
  unfold orientedPairs
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  have h := Matching.pair_mem_sources ht hp
  obtain ⟨m, hm, hi⟩ := List.mem_map.mp h.1
  obtain ⟨n, hn, hj⟩ := List.mem_map.mp h.2
  have hp' : p = (Sum.inl m, Sum.inr n) := Prod.ext hi.symm hj.symm
  rw [hp']
  simp [Matching.crossGamma, orientPair, derivative, pairConstant]

theorem reverse_common_coefficient {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (B.map Sum.inr) (A.map Sum.inl)) :
    Matching.coefficient (LaurentPolynomial R)
        (Matching.crossGamma (LaurentPolynomial R)
          (fun m n => (Fock.contractionCoefficient m n : LaurentPolynomial R))) t =
      LaurentPolynomial.C (t.sign : R) *
        ((orientedPairs t).map fun p => -pairConstant R p).prod := by
  unfold Matching.coefficient
  have hs : (t.sign : LaurentPolynomial R) = LaurentPolynomial.C (t.sign : R) := by simp
  rw [hs]
  congr 1
  unfold orientedPairs
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  have h := Matching.pair_mem_sources ht hp
  obtain ⟨n, hn, hi⟩ := List.mem_map.mp h.1
  obtain ⟨m, hm, hj⟩ := List.mem_map.mp h.2
  have hp' : p = (Sum.inr n, Sum.inl m) := Prod.ext hi.symm hj.symm
  rw [hp']
  simp [Matching.crossGamma, orientPair, derivative, pairConstant]

theorem constantTerm_weighted_C (c : R) (s p v : LaurentPolynomial R) :
    (s * (LaurentPolynomial.C c * p) * v).coeff 0 = c * (s * p * v).coeff 0 := by
  have he : s * (LaurentPolynomial.C c * p) * v = LaurentPolynomial.C c * (s * p * v) := by ring
  rw [he, constantTerm_C_mul]

theorem forward_term_constantTerm (L : ℕ) {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (A.map Sum.inl) (B.map Sum.inr))
    (d : ℕ) (hdegree : 2 * d + 2 = sourceEnergy A + sourceEnergy B)
    (hw : sourceEnergy A ≤ sourceEnergy B) (I J : Finset ℕ)
    (hIJ : doubledEnergy I = doubledEnergy J)
    (hcut : doubledEnergy I + sourceEnergy B ≤ 2 * L) :
    (actualTerm R L d t I J).coeff 0 = (commonTerm R L d t I J).coeff 0 := by
  classical
  by_cases hempty : t.remaining = []
  · have hp := forward_full_pole ht hempty d hdegree
    have hnot : ¬poleSum (orientedPairs t) ≤ d := by omega
    rw [actualTerm, full_forward_term_zero R L ht hempty d hdegree I J]
    simp only [commonTerm, hnot, ite_false, if_false, zero_mul, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply]
  · have hp := forward_partial_pole ht hempty d hdegree
    rw [actualTerm, forward_matching_coefficient R L ht,
      constantTerm_weighted_C, commonTerm, if_pos hp,
      forward_common_coefficient R ht, constantTerm_weighted_C]
    rw [forward_term_replacement R L ht hempty d hdegree hw I J hIJ hcut]

theorem reverse_term_constantTerm (L : ℕ) {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (B.map Sum.inr) (A.map Sum.inl))
    (d : ℕ) (hdegree : 2 * d + 2 = sourceEnergy A + sourceEnergy B)
    (hw : sourceEnergy A ≤ sourceEnergy B) (I J : Finset ℕ)
    (hIJ : doubledEnergy I = doubledEnergy J)
    (hcut : doubledEnergy I + sourceEnergy B ≤ 2 * L) :
    (actualTerm R L d t I J).coeff 0 =
      (commonTerm R L d t I J).coeff 0 + reverseScalar R L d t I J := by
  classical
  by_cases hempty : t.remaining = []
  · have hp := reverse_full_pole ht hempty d hdegree
    have hnot : ¬poleSum (orientedPairs t) ≤ d := by omega
    rw [actualTerm, full_reverse_term_value R L ht hempty d hw I J hcut]
    simp only [commonTerm, hnot, ite_false, if_false, zero_mul, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply, reverseScalar, hempty, ite_true, if_true, zero_add]
  · have hp := reverse_partial_pole ht hempty d hdegree
    rw [actualTerm, reverse_matching_coefficient R L ht,
      constantTerm_weighted_C, commonTerm, if_pos hp,
      reverse_common_coefficient R ht, constantTerm_weighted_C,
      reverseScalar, if_neg hempty, add_zero]
    rw [reverse_term_replacement R L ht hempty d hdegree hw I J hIJ hcut]

theorem colourEntry_normalList (L : ℕ) (A : List SourceIndex) (I J : Finset ℕ) :
    colourEntry R I J
        (Fock.normalList (LaurentPolynomial R) (A.map (normalSource R L))
          (TwoColour.kernel (LaurentPolynomial R) L)) = normalCoefficient R L A I J := by
  change kernelEntry R L I J
    (Fock.normalList (LaurentPolynomial R) (A.map (normalSource R L))) = _
  exact kernelEntry_normalList R L A I J

theorem productPolynomial_eq_sum (L d : ℕ) (A B : List SourceIndex) (I J : Finset ℕ) :
    productPolynomial R L d A B I J =
      ((Matching.terms A B).map fun t => actualTerm R L d t I J).sum := by
  let wEntry : Fock (LaurentPolynomial R) →ₗ[LaurentPolynomial R] LaurentPolynomial R :=
    (LinearMap.mulLeft (LaurentPolynomial R) ((LaurentPolynomial.T (R := R) 2 - 1) ^ d)).comp
      (colourEntry R I J)
  change wEntry
    (Fock.normalList (LaurentPolynomial R) (A.map (normalSource R L))
      (Fock.normalList (LaurentPolynomial R) (B.map (normalSource R L))
        (TwoColour.kernel (LaurentPolynomial R) L))) = _
  rw [Matching.normalList_product]
  unfold Matching.evaluate
  rw [map_list_sum]
  simp only [List.map_map, Function.comp_def, map_smul]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  have heta : t.remaining.map (fun a => ((normalSource R L a).1, (normalSource R L a).2)) =
      t.remaining.map (normalSource R L) := by
    apply List.map_congr_left
    intro a ha
    cases a <;> rfl
  rw [heta]
  simp only [wEntry, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    colourEntry_normalList, smul_eq_mul, actualTerm]
  ring

theorem constantTerm_list_sum (P : List (LaurentPolynomial R)) :
    P.sum.coeff 0 = (P.map fun p => p.coeff 0).sum := by
  induction P with
  | nil => simp
  | cons p P ih =>
    simp only [List.sum_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      ih, List.map_cons]

theorem forward_product_constantTerm (L : ℕ) (A B : List ℕ) (d : ℕ)
    (hdegree : 2 * d + 2 = sourceEnergy A + sourceEnergy B)
    (hw : sourceEnergy A ≤ sourceEnergy B) (I J : Finset ℕ)
    (hIJ : doubledEnergy I = doubledEnergy J)
    (hcut : doubledEnergy I + sourceEnergy B ≤ 2 * L) :
    (productPolynomial R L d (A.map Sum.inl) (B.map Sum.inr) I J).coeff 0 =
      (((Matching.terms (A.map Sum.inl) (B.map Sum.inr)).map
        fun t => commonTerm R L d t I J).sum).coeff 0 := by
  rw [productPolynomial_eq_sum, constantTerm_list_sum, constantTerm_list_sum]
  simp only [List.map_map, Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  exact forward_term_constantTerm R L ht d hdegree hw I J hIJ hcut

theorem reverse_product_constantTerm (L : ℕ) (A B : List ℕ) (d : ℕ)
    (hdegree : 2 * d + 2 = sourceEnergy A + sourceEnergy B)
    (hw : sourceEnergy A ≤ sourceEnergy B) (I J : Finset ℕ)
    (hIJ : doubledEnergy I = doubledEnergy J)
    (hcut : doubledEnergy I + sourceEnergy B ≤ 2 * L) :
    (productPolynomial R L d (B.map Sum.inr) (A.map Sum.inl) I J).coeff 0 =
      (((Matching.terms (B.map Sum.inr) (A.map Sum.inl)).map
        fun t => commonTerm R L d t I J).sum).coeff 0 +
      ((Matching.terms (B.map Sum.inr) (A.map Sum.inl)).map
        fun t => reverseScalar R L d t I J).sum := by
  rw [productPolynomial_eq_sum, constantTerm_list_sum, constantTerm_list_sum]
  simp only [List.map_map, Function.comp_def]
  have he : ((Matching.terms (B.map Sum.inr) (A.map Sum.inl)).map
      fun t => (actualTerm R L d t I J).coeff 0).sum =
      ((Matching.terms (B.map Sum.inr) (A.map Sum.inl)).map
        fun t => (commonTerm R L d t I J).coeff 0 + reverseScalar R L d t I J).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro t ht
    exact reverse_term_constantTerm R L ht d hdegree hw I J hIJ hcut
  rw [he, List.sum_map_add]

theorem product_residue (L : ℕ) (A B : List ℕ) (d : ℕ)
    (hdegree : 2 * d + 2 = sourceEnergy A + sourceEnergy B)
    (hw : sourceEnergy A ≤ sourceEnergy B) (I J : Finset ℕ)
    (hIJ : doubledEnergy I = doubledEnergy J)
    (hcut : doubledEnergy I + sourceEnergy B ≤ 2 * L) :
    (productPolynomial R L d (A.map Sum.inl) (B.map Sum.inr) I J).coeff 0 -
        ((-1 : ℤˣ) ^ (A.length * B.length)) •
          (productPolynomial R L d (B.map Sum.inr) (A.map Sum.inl) I J).coeff 0 =
      - (((-1 : ℤˣ) ^ (A.length * B.length)) •
        ((Matching.terms (B.map Sum.inr) (A.map Sum.inl)).map
          fun t => reverseScalar R L d t I J).sum) := by
  have hc : (((Matching.terms (A.map Sum.inl) (B.map Sum.inr)).map
      fun t => commonTerm R L d t I J).sum).coeff 0 =
      ((-1 : ℤˣ) ^ (A.length * B.length)) •
        (((Matching.terms (B.map Sum.inr) (A.map Sum.inl)).map
          fun t => commonTerm R L d t I J).sum).coeff 0 := by
    simpa only [Units.smul_def, AddMonoidAlgebra.coeff_smul_apply] using
      congrArg (fun p : LaurentPolynomial R => p.coeff 0) (common_sum_exchange R L d A B I J)
  rw [forward_product_constantTerm R L A B d hdegree hw I J hIJ hcut,
    reverse_product_constantTerm R L A B d hdegree hw I J hIJ hcut, hc, smul_add]
  abel

theorem augmentationEntry_normalList (A : List (OneParticle R × OneParticle R)) :
    augmentationEntry R (Fock.normalList R A) = if A = [] then 1 else 0 :=
  Fock.augmentation_normalList_one R A

theorem augmentationEntry_selected (D : ℕ) (γ : SourceIndex → SourceIndex → R)
    (x : SourceIndex → OneParticle R × OneParticle R) (T : List (Matching.Term SourceIndex))
    (hfull : ∀ t ∈ T, t.remaining = [] → poleSum (orientedPairs t) = D) :
    augmentationEntry R (Matching.selectedEvaluate R 0 D γ Matching.crossPole x T) =
      fullMatchingSum R γ T := by
  simp only [Matching.selectedEvaluate, fullMatchingSum, map_list_sum,
    List.map_map, Function.comp_def, map_smul]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  rw [augmentationEntry_normalList]
  simp only [List.map_eq_nil_iff]
  by_cases he : t.remaining = []
  · have hp := hfull t ht he
    simp [crossPole_sum, hp, he, smul_eq_mul]
  · simp [he, smul_eq_mul]

theorem fullMatchingSum_exchange (A B : List ℕ) (d : ℕ)
    (hdegree : 2 * d + 2 = sourceEnergy A + sourceEnergy B) :
    fullMatchingSum R (Matching.crossGamma R (fun m n => (Fock.contractionCoefficient m n : R)))
        (Matching.terms (A.map Sum.inl) (B.map Sum.inr)) =
      ((-1 : ℤˣ) ^ (A.length * B.length)) •
        fullMatchingSum R (Matching.crossGamma R (fun m n => (Fock.contractionCoefficient m n : R)))
          (Matching.terms (B.map Sum.inr) (A.map Sum.inl)) := by
  let x : SourceIndex → OneParticle R × OneParticle R := fun _ => (0, 0)
  have h := Matching.selected_matching_exchange R 0 (d + 1)
    (fun m n => (Fock.contractionCoefficient m n : R)) x A B
  have he := congrArg (augmentationEntry R) h
  rw [Units.smul_def, map_zsmul,
    augmentationEntry_selected R (d + 1) _ x _
      (fun t ht hempty => forward_full_pole ht hempty d hdegree),
    augmentationEntry_selected R (d + 1) _ x _
      (fun t ht hempty => reverse_full_pole ht hempty d hdegree)] at he
  simpa only [Units.smul_def] using he

theorem finiteVector_single (L : ℕ) (i : Fin L) :
    finiteVector R L (Pi.single i (1 : R)) = Finsupp.single (i : ℕ) 1 := by
  classical
  simp [finiteVector, Pi.single_apply]

theorem vacuumSource_forward (L m n : ℕ) (hn : n < L) :
    Fock.coordinateDual R (vacuumSource R L (Sum.inl m)).2
        (vacuumSource R L (Sum.inr n)).1 = (Fock.contractionCoefficient m n : R) := by
  change Fock.coordinateDual R (finiteVector R L (fun k => (negativeCoefficient m k : R)))
    (Finsupp.single n 1) = _
  rw [← finiteVector_single R L ⟨n, hn⟩, coordinateDual_finiteVector]
  simp [Pi.single_apply, negativeCoefficient, Fock.contractionCoefficient, Nat.add_comm]

theorem vacuumSource_left_list (L : ℕ) (A : Index L) :
    ((A.val.sort.map Sum.inl).map (vacuumSource R L)) = plainList R L (sourceWord R L A) := by
  simp only [plainList, sourceWord, List.map_map, Function.comp_def, vacuumSource]

theorem vacuumSource_right_vacuum (L : ℕ) (B : Index L) :
    Fock.normalList R ((B.val.sort.map Sum.inr).map (vacuumSource R L)) 1 = Fock.basis R B.val := by
  rw [Fock.normalList_one, Fock.basis_eq_sorted_prod]
  simp only [List.map_map, Function.comp_def, vacuumSource, Fock.generator]
  rfl

theorem vacuum_matching_coefficient (L : ℕ) (A B : Index L) {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (A.val.sort.map Sum.inl) (B.val.sort.map Sum.inr)) :
    Matching.coefficient R
        (fun i j => Fock.coordinateDual R (vacuumSource R L i).2 (vacuumSource R L j).1) t =
      Matching.coefficient R
        (Matching.crossGamma R (fun m n => (Fock.contractionCoefficient m n : R))) t := by
  unfold Matching.coefficient
  congr 1
  apply congrArg List.prod
  apply List.map_congr_left
  intro p hp
  have h := Matching.pair_mem_sources ht hp
  obtain ⟨m, hm, hi⟩ := List.mem_map.mp h.1
  obtain ⟨n, hn, hj⟩ := List.mem_map.mp h.2
  have hnB : n ∈ B.val := by simpa only [Finset.mem_sort] using hn
  have hnL : n < L := Finset.mem_range.mp (Finset.mem_powerset.mp B.property hnB)
  have hp' : p = (Sum.inl m, Sum.inr n) := Prod.ext hi.symm hj.symm
  rw [hp']
  simp only [vacuumSource_forward R L m n hnL, Matching.crossGamma]

theorem matrix_single_vacuum_eq_fullMatchingSum (L : ℕ) (A B : Index L) :
    matrix R L (Pi.single A 1) ⟨∅, by simp⟩ B =
      fullMatchingSum R
        (Matching.crossGamma R (fun m n => (Fock.contractionCoefficient m n : R)))
        (Matching.terms (A.val.sort.map Sum.inl) (B.val.sort.map Sum.inr)) := by
  rw [matrix_single_vacuum, ← vacuumSource_left_list, ← vacuumSource_right_vacuum]
  have h := Matching.full_matching_vacuum R
    (fun i => (vacuumSource R L i).1) (fun i => (vacuumSource R L i).2)
    (A.val.sort.map Sum.inl) (B.val.sort.map Sum.inr)
  change Fock.augmentation R
    (Fock.normalList R ((A.val.sort.map Sum.inl).map (vacuumSource R L))
      (Fock.normalList R ((B.val.sort.map Sum.inr).map (vacuumSource R L)) 1)) = _
  rw [h]
  unfold fullMatchingSum
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  rw [vacuum_matching_coefficient R L A B ht]

theorem reverse_gamma_coefficient {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (B.map Sum.inr) (A.map Sum.inl)) :
    Matching.coefficient R
        (Matching.crossGamma R (fun m n => (Fock.contractionCoefficient m n : R))) t =
      (t.sign : R) *
        ((orientedPairs t).map fun p => -(Fock.contractionCoefficient p.1 p.2 : R)).prod := by
  unfold Matching.coefficient
  congr 1
  unfold orientedPairs
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  have h := Matching.pair_mem_sources ht hp
  obtain ⟨n, hn, hi⟩ := List.mem_map.mp h.1
  obtain ⟨m, hm, hj⟩ := List.mem_map.mp h.2
  have hp' : p = (Sum.inr n, Sum.inl m) := Prod.ext hi.symm hj.symm
  rw [hp']
  simp only [Matching.crossGamma, Function.comp_def, orientPair, derivative]

theorem neg_contraction_product (P : List (ℕ × ℕ)) :
    (P.map fun p => -(Fock.contractionCoefficient p.1 p.2 : R)).prod =
      (P.map fun p => (Fock.contractionCoefficient p.2 p.1 : R)).prod * (-1 : R) ^ poleSum P := by
  have hn : (P.map fun p => -(Fock.contractionCoefficient p.1 p.2 : R)).prod =
      (-1 : R) ^ P.length * (P.map fun p => (Fock.contractionCoefficient p.1 p.2 : R)).prod := by
    simpa only [List.map_map, Function.comp_def, List.length_map] using
      List.prod_map_neg (P.map fun p => (Fock.contractionCoefficient p.1 p.2 : R))
  rw [hn]
  exact (contraction_product_reversal R P).symm

theorem reverse_fullMatchingSum (A B : List ℕ) (d : ℕ)
    (hdegree : 2 * d + 2 = sourceEnergy A + sourceEnergy B) :
    fullMatchingSum R (Matching.crossGamma R (fun m n => (Fock.contractionCoefficient m n : R)))
        (Matching.terms (B.map Sum.inr) (A.map Sum.inl)) =
      (-1 : R) ^ (d + 1) * reverseFullSum R A B := by
  unfold fullMatchingSum reverseFullSum
  rw [← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  by_cases hempty : t.remaining = []
  · have hp := reverse_full_pole ht hempty d hdegree
    rw [if_pos hempty, if_pos hempty, reverse_gamma_coefficient R ht,
      neg_contraction_product, hp]
    ring
  · simp only [hempty, ite_false, if_false, mul_zero]

theorem reverseScalar_sum (L d : ℕ) (A B : List ℕ) (I J : Finset ℕ) :
    ((Matching.terms (B.map Sum.inr) (A.map Sum.inl)).map
        fun t => reverseScalar R L d t I J).sum =
      (colourBasis R).repr (TwoColour.kernel R L) (colourIndex I J) *
        ((-1 : R) ^ d * reverseFullSum R A B) := by
  unfold reverseScalar reverseFullSum
  rw [← List.sum_map_mul_left, ← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  by_cases hempty : t.remaining = []
  · simp only [hempty, ite_true, if_true]
    ring
  · simp only [hempty, ite_false, if_false, mul_zero]

theorem product_residue_scalar_lists (L : ℕ) (A B : List ℕ) (d : ℕ)
    (hdegree : 2 * d + 2 = sourceEnergy A + sourceEnergy B)
    (hw : sourceEnergy A ≤ sourceEnergy B) (I J : Finset ℕ)
    (hIJ : doubledEnergy I = doubledEnergy J)
    (hcut : doubledEnergy I + sourceEnergy B ≤ 2 * L) :
    (productPolynomial R L d (A.map Sum.inl) (B.map Sum.inr) I J).coeff 0 -
        ((-1 : ℤˣ) ^ (A.length * B.length)) •
          (productPolynomial R L d (B.map Sum.inr) (A.map Sum.inl) I J).coeff 0 =
      (colourBasis R).repr (TwoColour.kernel R L) (colourIndex I J) *
        fullMatchingSum R
          (Matching.crossGamma R (fun m n => (Fock.contractionCoefficient m n : R)))
          (Matching.terms (A.map Sum.inl) (B.map Sum.inr)) := by
  rw [product_residue R L A B d hdegree hw I J hIJ hcut,
    reverseScalar_sum, fullMatchingSum_exchange R A B d hdegree,
    reverse_fullMatchingSum R A B d hdegree]
  simp only [Units.smul_def, zsmul_eq_mul]
  rw [pow_succ]
  ring

theorem product_residue_scalar (L : ℕ) (A B : Index L) (d : ℕ)
    (hdegree : 2 * d + 2 = sourceEnergy A.val.sort + sourceEnergy B.val.sort)
    (hw : sourceEnergy A.val.sort ≤ sourceEnergy B.val.sort) (I J : Finset ℕ)
    (hIJ : doubledEnergy I = doubledEnergy J)
    (hcut : doubledEnergy I + sourceEnergy B.val.sort ≤ 2 * L) :
    (productPolynomial R L d (A.val.sort.map Sum.inl) (B.val.sort.map Sum.inr) I J).coeff 0 -
        ((-1 : ℤˣ) ^ (A.val.sort.length * B.val.sort.length)) •
          (productPolynomial R L d (B.val.sort.map Sum.inr) (A.val.sort.map Sum.inl) I J).coeff 0 =
      (colourBasis R).repr (TwoColour.kernel R L) (colourIndex I J) *
        matrix R L (Pi.single A 1) ⟨∅, by simp⟩ B := by
  rw [matrix_single_vacuum_eq_fullMatchingSum]
  generalize ha : A.val.sort = a at hdegree hw ⊢
  generalize hb : B.val.sort = b at hdegree hw hcut ⊢
  exact product_residue_scalar_lists R L a b d hdegree hw I J hIJ hcut

theorem normalMatrix_mul {L : ℕ} (S T : List ((Fin L → R) × (Fin L → R))) (I J : Index L) :
    (normalMatrix R L S * normalMatrix R L T) I J =
      (Fock.basis R).repr
        (Fock.normalList R (plainList R L S)
          (Fock.normalList R (plainList R L T) (Fock.basis R J.val))) I.val := by
  classical
  rw [Matrix.mul_apply]
  simp only [normalMatrix]
  have hcomp := KernelRectangle.coefficientMatrix_comp_projection (Fock.basis R)
    (fun I : Index L => I.val) (Fock.normalList R (plainList R L T))
    (Fock.normalList R (plainList R L S)) I J
  have hfixed := finiteProjection_normalList R T (Fock.basis R J.val)
    (finiteProjection_basis R J.val (Finset.mem_powerset.mp J.property))
  change (Fock.basis R).repr (Fock.normalList R (plainList R L S)
    (finiteProjection R L (Fock.normalList R (plainList R L T) (Fock.basis R J.val)))) I.val = _ at hcomp
  rw [hfixed] at hcomp
  rw [hcomp]
  apply Finset.sum_congr rfl
  intro k hk
  exact mul_comm _ _

theorem kernel_normalMatrix {L : ℕ} (S : List ((Fin L → R) × (Fin L → R))) (I J : Index L) :
    (dualSign J.val : R) * (colourBasis R).repr
        (Fock.normalList R (TwoColour.colouredList R L S) (TwoColour.kernel R L))
        (colourIndex I.val J.val) = normalMatrix R L S I J := by
  rw [normalList_kernel_coefficient]
  have hs : (dualSign J.val : R) * (dualSign J.val : R) = 1 := by
    have h := congrArg (fun z : ℤ => (z : R)) (dualSign_mul_self J.val)
    simpa only [Int.cast_mul, Int.cast_one] using h
  change (dualSign J.val : R) * ((dualSign J.val : R) * _) = _
  rw [← mul_assoc, hs, one_mul]
  rfl

theorem normalLists_kernel_coefficient {L : ℕ}
    (S T : List ((Fin L → R) × (Fin L → R))) (I J : Index L) :
    (colourBasis R).repr
        (Fock.normalList R (TwoColour.colouredList R L S)
          (Fock.normalList R (TwoColour.colouredList R L T) (TwoColour.kernel R L)))
        (colourIndex I.val J.val) =
      (dualSign J.val : R) * (normalMatrix R L S * normalMatrix R L T) I J := by
  rw [normalList_kernel_coevaluation, normalMatrix_mul]
  simp only [map_sum, map_smul, normalList_leftInclusion_mul_right,
    Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
    leftInclusion_right_coefficient]
  simp [Finset.mem_powerset.mp J.property]

theorem normalMatrix_scaled {L : ℕ} (A I J : Index L) :
    normalMatrix (LaurentPolynomial R) L
        ((A.val.sort.map Sum.inl).map (sourceCoefficients R L)) I J =
      scaledMatrix R L A I J := by
  rw [← kernel_normalMatrix, normal_remainder_kernel]
  simp only [List.map_map, Function.comp_def, sourceSymbol, scaledMatrix]

theorem normalMatrix_unscaled {L : ℕ} (B I J : Index L) :
    normalMatrix (LaurentPolynomial R) L
        ((B.val.sort.map Sum.inr).map (sourceCoefficients R L)) I J =
      LaurentPolynomial.C (matrix R L (Pi.single B 1) I J) := by
  rw [← kernel_normalMatrix, normal_remainder_kernel]
  simpa only [List.map_map, Function.comp_def, sourceSymbol] using
    unscaledMatrix_eq_constant R L B I J

theorem sourceEnergy_sort (I : Finset ℕ) : sourceEnergy I.sort = doubledEnergy I := by
  simpa only [sourceEnergy, Matching.weight, doubledEnergy, id_eq, Finset.sort_toFinset] using
    (List.sum_toFinset (fun m : ℕ => 2 * m + 1) (I.sort_nodup (· ≤ ·))).symm

theorem productPolynomial_normalMatrix (L d : ℕ) (A B : List SourceIndex) (I J : Index L) :
    productPolynomial R L d A B I.val J.val =
      (dualSign J.val : LaurentPolynomial R) *
        ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
          (normalMatrix (LaurentPolynomial R) L (A.map (sourceCoefficients R L)) *
            normalMatrix (LaurentPolynomial R) L (B.map (sourceCoefficients R L))) I J) := by
  change (LaurentPolynomial.T (R := R) 2 - 1) ^ d *
    (colourBasis (LaurentPolynomial R)).repr
      (Fock.normalList (LaurentPolynomial R) (A.map (normalSource R L))
        (Fock.normalList (LaurentPolynomial R) (B.map (normalSource R L))
          (TwoColour.kernel (LaurentPolynomial R) L))) (colourIndex I.val J.val) = _
  rw [normalSource_list, normalSource_list, normalLists_kernel_coefficient]
  ring

theorem forward_productPolynomial_matrix (L d : ℕ) (A B I J : Index L) :
    productPolynomial R L d (A.val.sort.map Sum.inl) (B.val.sort.map Sum.inr) I.val J.val =
      (dualSign J.val : LaurentPolynomial R) *
        ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
          (scaledMatrix R L A * constantMatrix R L B) I J) := by
  rw [productPolynomial_normalMatrix]
  simp only [Matrix.mul_apply, normalMatrix_scaled, normalMatrix_unscaled, constantMatrix]

theorem reverse_productPolynomial_matrix (L d : ℕ) (A B I J : Index L) :
    productPolynomial R L d (B.val.sort.map Sum.inr) (A.val.sort.map Sum.inl) I.val J.val =
      (dualSign J.val : LaurentPolynomial R) *
        ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
          (constantMatrix R L B * scaledMatrix R L A) I J) := by
  rw [productPolynomial_normalMatrix]
  simp only [Matrix.mul_apply, normalMatrix_scaled, normalMatrix_unscaled, constantMatrix]

theorem kernel_coefficient_identity {L : ℕ} (I J : Index L) :
    (dualSign J.val : R) * (colourBasis R).repr (TwoColour.kernel R L) (colourIndex I.val J.val) =
      if I = J then 1 else 0 := by
  have h := kernel_normalMatrix R (L := L) [] I J
  simp only [TwoColour.colouredList, List.map_nil, Fock.normalList_nil,
    LinearMap.id_apply, normalMatrix, plainList, Module.Basis.repr_self_apply] at h
  have he : J.val = I.val ↔ I = J := by
    constructor
    · intro h
      exact Subtype.ext h.symm
    · intro h
      subst J
      rfl
  simpa only [he] using h

theorem weighted_matrix_residue (L : ℕ) (A B I J : Index L) (d : ℕ)
    (hdegree : 2 * d + 2 = sourceEnergy A.val.sort + sourceEnergy B.val.sort)
    (hw : sourceEnergy A.val.sort ≤ sourceEnergy B.val.sort)
    (hIJ : doubledEnergy I.val = doubledEnergy J.val)
    (hcut : doubledEnergy I.val + sourceEnergy B.val.sort ≤ 2 * L) :
    ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
        (scaledMatrix R L A * constantMatrix R L B) I J).coeff 0 -
      ((-1 : ℤˣ) ^ (A.val.sort.length * B.val.sort.length)) •
        ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
          (constantMatrix R L B * scaledMatrix R L A) I J).coeff 0 =
      (if I = J then (1 : R) else 0) * matrix R L (Pi.single A 1) ⟨∅, by simp⟩ B := by
  let a := ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
    (scaledMatrix R L A * constantMatrix R L B) I J).coeff 0
  let b := ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
    (constantMatrix R L B * scaledMatrix R L A) I J).coeff 0
  let ε : R := (dualSign J.val : R)
  let u : ℤˣ := (-1) ^ (A.val.sort.length * B.val.sort.length)
  let k : R := (colourBasis R).repr (TwoColour.kernel R L) (colourIndex I.val J.val)
  let l : R := matrix R L (Pi.single A 1) ⟨∅, by simp⟩ B
  have h := product_residue_scalar R L A B d hdegree hw I.val J.val hIJ hcut
  rw [forward_productPolynomial_matrix, reverse_productPolynomial_matrix] at h
  have hC : (dualSign J.val : LaurentPolynomial R) = LaurentPolynomial.C (dualSign J.val : R) := by simp
  rw [hC, constantTerm_C_mul, constantTerm_C_mul] at h
  change ε * a - u • (ε * b) = k * l at h
  have he := congrArg (fun z : R => ε * z) h
  have hs : ε * ε = 1 := by
    simpa only [ε, Int.cast_mul, Int.cast_one] using
      congrArg (fun z : ℤ => (z : R)) (dualSign_mul_self J.val)
  have hk : ε * k = if I = J then 1 else 0 := kernel_coefficient_identity R I J
  change a - u • b = (if I = J then (1 : R) else 0) * l
  simp only [Units.smul_def, zsmul_eq_mul] at he ⊢
  have hleft : ε * (ε * a - (((u : ℤ) : R) * (ε * b))) =
      (ε * ε) * (a - ((u : ℤ) : R) * b) := by ring
  have hright : ε * (k * l) = (ε * k) * l := by ring
  rw [hleft, hs, one_mul, hright, hk] at he
  exact he

end Lemmata.FockCircuits.FiniteIdentity
end
end

section
-- module Solutions.OAIQ684.VPVNP_ShiftedPairing
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.instFiniteEntry _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.instFiniteEquationIndex _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.MotifParameters.Data.instFiniteEntry _root_.OAI.Computability.VPVNP.MotifParameters.Data.instFiniteOutput _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The integral pairing for shifted crossing

Appendix B of *VP and VNP differ over every field* gives the coefficient of the
full fermionic contraction as a signed binomial determinant. In each sector of
fixed particle number, Cauchy–Binet expresses this determinant as a Gram matrix
of Pascal minors. A nonzero minor can only lower the energy of the intermediate
index. This proves that the pairing on the entire energy cutoff is unimodular.

Its integral inverse acts on the first operator index in both crossing terms.
The two factorization index sets can have different sizes, and each gives a
flattening rank bound after specialization to an arbitrary field.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

section

open Set

variable {R I J K : Type*} [CommRing R] [LinearOrder I] [LinearOrder J] [LinearOrder K]

/-- Transposition exchanges the two index sets of every minor. -/
theorem compound_transpose (m : ℕ) (A : Matrix I J R) :
    compound m A.transpose = (compound m A).transpose := by
  ext s t
  exact Matrix.det_transpose _

variable [Fintype I] [Fintype J] [Fintype K]

private theorem compound_eq_toMatrix (m : ℕ) (A : Matrix I J R) :
    compound m A = LinearMap.toMatrix ((Pi.basisFun R J).exteriorPower m)
      ((Pi.basisFun R I).exteriorPower m) (exteriorPower.map m A.mulVecLin) := by
  ext s t
  rw [LinearMap.toMatrix_apply, exteriorPower.basis_repr_apply, exteriorPower.basis_apply,
    exteriorPower.map_apply_ιMulti_family, exteriorPower.ιMulti_family,
    exteriorPower.ιMultiDual_apply_ιMulti]
  rw [← Matrix.det_transpose]
  apply congrArg Matrix.det
  ext i j
  simp [Module.Basis.coord_apply, Pi.basisFun_apply]

/-- Cauchy–Binet over an arbitrary commutative ring. -/
theorem compound_mul (m : ℕ) (A : Matrix I J R) (B : Matrix J K R) :
    compound m (A * B) = compound m A * compound m B := by
  rw [compound_eq_toMatrix, compound_eq_toMatrix, compound_eq_toMatrix, Matrix.mulVecLin_mul,
    exteriorPower.map_comp, LinearMap.toMatrix_comp _ ((Pi.basisFun R J).exteriorPower m)]

end

/-- If an integer Pascal minor is nonzero, each selected column index is at
most the corresponding selected row index. -/
theorem pascalMinor_support {m n : ℕ} (r c : Fin m → Fin n)
    (hr : StrictMono r) (hc : StrictMono c)
    (hdet : Matrix.det (Matrix.of fun i j => ((r i).val.choose (c j).val : ℤ)) ≠ 0) :
    ∀ k, c k ≤ r k := by
  classical
  intro k
  by_contra! hbad
  apply hdet
  rw [Matrix.det_apply]
  apply Finset.sum_eq_zero
  intro σ _
  simp only [Matrix.of_apply]
  suffices ∃ i, σ i ≤ k ∧ k ≤ i by
    obtain ⟨i, hrow, hcol⟩ := this
    have hlt : r (σ i) < c i :=
      (hr.monotone hrow).trans_lt (hbad.trans_le (hc.monotone hcol))
    have hzero : ((r (σ i)).val.choose (c i).val : ℤ) = 0 := by
      simp [Nat.choose_eq_zero_of_lt hlt]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero, smul_zero]
  by_contra! hall
  have maps : Set.MapsTo σ.symm (Finset.Iic k : Finset (Fin m)) (Finset.Iio k) := by
    intro j hj
    apply Finset.mem_Iio.mpr
    apply hall (σ.symm j)
    simpa using (Finset.mem_Iic.mp hj)
  have hcard := Finset.card_le_card_of_injOn σ.symm maps σ.symm.injective.injOn
  simp at hcard

/-- Every principal minor of the integer Pascal matrix has determinant one. -/
theorem pascalMinor_diagonal {m n : ℕ} (r : Fin m → Fin n) (hr : StrictMono r) :
    Matrix.det (Matrix.of fun i j => ((r i).val.choose (r j).val : ℤ)) = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · simp
  · intro i j hij
    have hij' : (r i).val < (r j).val := hr (show i < j from hij)
    simp [Nat.choose_eq_zero_of_lt hij']

open scoped BigOperators Matrix
open Set.powersetCard

/-- The Gram matrix of Pascal's triangle gives the contraction kernel. -/
theorem pascalGram (n : ℕ) (i j : Fin n) :
    (pascalMatrix n * (pascalMatrix n)ᵀ) i j = ((i.val + j.val).choose i.val : ℤ) := by
  change ∑ k : Fin n, (i.val.choose k.val : ℤ) * (j.val.choose k.val : ℤ) = _
  norm_cast
  rw [Fin.sum_univ_eq_sum_range (fun k => i.val.choose k * j.val.choose k), add_comm i.val j.val,
    Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  calc
    _ = ∑ k ∈ Finset.range (i.val + 1), i.val.choose k * j.val.choose k := by
      refine (Finset.sum_subset (Finset.range_mono i.isLt) ?_).symm
      intro k _ hk
      rw [Nat.choose_eq_zero_of_lt (by simpa [Finset.mem_range] using hk), zero_mul]
    _ = _ := Finset.sum_congr rfl fun k hk => by
      rw [Nat.choose_symm (Finset.mem_range_succ_iff.mp hk), mul_comm]

/-- Doubling removes all half-integral mode energies in a fixed occupation sector. -/
theorem doubledSectorEnergy_eq {n m : ℕ} (I : Set.powersetCard (Fin n) m) :
    doubledSectorEnergy I = 2 * ∑ k : Fin m, (ofFinEmbEquiv.symm I k).val + m := by
  simp [doubledSectorEnergy, Finset.sum_add_distrib, Finset.mul_sum]

private theorem sectorEnergy_le {n m : ℕ} {I J : Set.powersetCard (Fin n) m}
    (h : ∀ k, ofFinEmbEquiv.symm J k ≤ ofFinEmbEquiv.symm I k) :
    doubledSectorEnergy J ≤ doubledSectorEnergy I :=
  Finset.sum_le_sum fun k _ => by
    have hh : (ofFinEmbEquiv.symm J k).val ≤ (ofFinEmbEquiv.symm I k).val := h k
    omega

private theorem sectorEnergy_lt {n m : ℕ} {I J : Set.powersetCard (Fin n) m}
    (hne : J ≠ I) (h : ∀ k, ofFinEmbEquiv.symm J k ≤ ofFinEmbEquiv.symm I k) :
    doubledSectorEnergy J < doubledSectorEnergy I := by
  obtain ⟨k, hk⟩ : ∃ k, ofFinEmbEquiv.symm J k < ofFinEmbEquiv.symm I k := by
    by_contra! hall
    apply hne
    apply ofFinEmbEquiv.symm.injective
    ext k
    exact le_antisymm (h k) (hall k)
  apply Finset.sum_lt_sum
  · intro k _
    have hh : (ofFinEmbEquiv.symm J k).val ≤ (ofFinEmbEquiv.symm I k).val := h k
    omega
  · refine ⟨k, Finset.mem_univ _, ?_⟩
    change (ofFinEmbEquiv.symm J k).val < (ofFinEmbEquiv.symm I k).val at hk
    omega

private theorem pascalSupport {n m : ℕ} {I J : Set.powersetCard (Fin n) m}
    (h : compound m (pascalMatrix n) I J ≠ 0) :
    ∀ k, ofFinEmbEquiv.symm J k ≤ ofFinEmbEquiv.symm I k :=
  pascalMinor_support _ _ (ofFinEmbEquiv.symm I).strictMono (ofFinEmbEquiv.symm J).strictMono h

/-- No intermediate index outside the energy cutoff contributes to Cauchy–Binet. -/
theorem sectorPascal_gram (n m bound : ℕ) :
    (compound m (pascalMatrix n * (pascalMatrix n)ᵀ)).submatrix
        (fun I : EnergySector n m bound => I.val) Subtype.val =
      sectorPascal n m bound * (sectorPascal n m bound)ᵀ := by
  classical
  rw [compound_mul, compound_transpose]
  ext I J
  simp only [sectorPascal, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply]
  let good := fun K : Set.powersetCard (Fin n) m => doubledSectorEnergy K ≤ bound
  rw [← Fintype.sum_subtype_add_sum_subtype good]
  suffices ∑ K : {K // ¬good K},
      compound m (pascalMatrix n) I.val K.val * compound m (pascalMatrix n) J.val K.val = 0 by
    rw [this, add_zero]
  apply Finset.sum_eq_zero
  intro K _
  have hzero : compound m (pascalMatrix n) I.val K.val = 0 := by
    by_contra hn
    exact K.property ((sectorEnergy_le (pascalSupport hn)).trans I.property)
  rw [hzero, zero_mul]

/-- The restricted matrix of Pascal minors has determinant one, including ties in energy. -/
theorem sectorPascal_det (n m bound : ℕ) : (sectorPascal n m bound).det = 1 := by
  classical
  let grade : EnergySector n m bound → ℕᵒᵈ := fun I => doubledSectorEnergy I.val
  have htri : (sectorPascal n m bound).BlockTriangular grade := by
    intro I J hlt
    by_contra hn
    exact (not_lt_of_ge (sectorEnergy_le (pascalSupport hn))) hlt
  have hblocks (k : ℕᵒᵈ) : (sectorPascal n m bound).toSquareBlock grade k = 1 := by
    ext I J
    rw [Matrix.one_apply]
    split_ifs with hIJ
    · subst J
      exact pascalMinor_diagonal _ (ofFinEmbEquiv.symm I.val.val).strictMono
    · by_contra hn
      have hne : J.val.val ≠ I.val.val :=
        fun heq => hIJ (Subtype.ext (Subtype.ext heq.symm))
      have hlt := sectorEnergy_lt hne (pascalSupport hn)
      have heq : doubledSectorEnergy I.val.val = doubledSectorEnergy J.val.val :=
        I.property.trans J.property.symm
      omega
  simp [htri.det, hblocks]

/-- Equation (B.1)'s integral pairing in each fixed-cardinality sector is unimodular. -/
theorem sectorPairing_isUnit (n m bound : ℕ) : IsUnit (sectorPairing n m bound) := by
  classical
  have hgram : (fun i j : Fin n => ((i.val + j.val).choose i.val : ℤ)) =
      pascalMatrix n * (pascalMatrix n)ᵀ := by
    ext i j
    exact (pascalGram n i j).symm
  have hfactor : sectorPairing n m bound =
      Matrix.diagonal (fun I : EnergySector n m bound => crossingRowSign I.val) *
        (sectorPascal n m bound * (sectorPascal n m bound)ᵀ) := by
    rw [← sectorPascal_gram]
    ext I J
    rw [Matrix.diagonal_mul]
    simp only [sectorPairing, hgram, Matrix.submatrix_apply]
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [hfactor, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, sectorPascal_det,
    Matrix.det_diagonal, one_mul, mul_one]
  exact IsUnit.prod_univ_iff.mpr fun I => isUnit_one.neg.pow _

/-- The simultaneous pairing on every nonempty state under the energy cutoff has
an integral inverse. -/
theorem crossingPairing_isUnit (n bound : ℕ) : IsUnit (crossingPairing n bound) :=
  (Pi.isUnit_iff.mpr fun m : Fin n => sectorPairing_isUnit n (m.val + 1) bound).map
    (Matrix.blockDiagonal'RingHom (fun m : Fin n => EnergySector n (m.val + 1) bound) ℤ)

private theorem mixFactors {I K : Type*} [Fintype I] [Fintype K]
    (w : I → ℤ) (f : K → I → ℤ) (g : K → ℤ) :
    ∑ k, (∑ i, w i * f k i) * g k = ∑ i, w i * ∑ k, f k i * g k := by
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Apply the inverse of the integral pairing on the first index in both crossing
families. This preserves the original two index sets of factors. -/
theorem normalizeCrossing {X Y K L : Type*}
    [Fintype X] [DecidableEq X] [DecidableEq Y] [Fintype K] [Fintype L]
    (a b : K → X → Y → ℤ) (c d : L → X → Y → ℤ)
    (G : Matrix X X ℤ) (hG : IsUnit G)
    (h : ∀ i j α β, ∑ k, a k i α * b k j β + ∑ l, c l i β * d l j α
      = G i j * (if α = β then 1 else 0)) :
    ∃ (a' : K → X → Y → ℤ) (c' : L → X → Y → ℤ),
      ∀ i j α β, ∑ k, a' k i α * b k j β + ∑ l, c' l i β * d l j α
        = (if i = j then 1 else 0) * (if α = β then 1 else 0) := by
  obtain ⟨u, rfl⟩ := hG
  let H : Matrix X X ℤ := ↑u⁻¹
  refine ⟨fun k i α => ∑ t, H i t * a k t α, fun l i β => ∑ t, H i t * c l t β, ?_⟩
  intro i j α β
  rw [mixFactors (H i) (fun k t => a k t α) (fun k => b k j β),
      mixFactors (H i) (fun l t => c l t β) (fun l => d l j α)]
  simp_rw [← Finset.sum_add_distrib, ← mul_add, h, ← mul_assoc, ← Finset.sum_mul]
  have hHG : H * (u : Matrix X X ℤ) = 1 := Units.inv_mul u
  exact congrArg (fun v : ℤ => v * (if α = β then 1 else 0))
    (by simpa only [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hHG i) j)

end Crossing

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ShiftedFactorization
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The two energy cutoffs in the shifted crossing

Appendix B of *VP and VNP differ over every field* extracts `[z^(-s-1) w^s]`
from a product of two normally ordered fermionic fields times `(z-w)^L`.
On the exterior basis of occupation states in the first `N` modes, the two orders
of the product give different finite matrix factorizations over the integers.
All energy variables are doubled to keep track of the half-integral mode energies.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

open scoped BigOperators

variable {N : ℕ}

variable {S I J : Type*} [Fintype S] (energy : S → ℤ)

private theorem sum_restrict {B : ℤ} (f : S → ℤ)
    (hf : ∀ x, B < energy x → f x = 0) :
    ∑ x : S, f x = ∑ x : Cutoff energy B, f x.val := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter fun x : S => energy x ≤ B)
    (by simp) f]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro x _ hx
  apply hf
  simpa using hx

/-- For `[z^(-s-1) w^s]`, the first product has the intermediate bound
`E+H+2*s` in doubled energy, and the reversed product has `E+H-2*s`.
The two product-coordinate types display both exact integer factorizations. -/
theorem shiftedBlockFactorization (h h' H E s : ℤ) (m L : ℕ)
    (hL : 2 * (L : ℤ) = h + h' - 2) (hh : h ≤ H) (hh' : h' ≤ H)
    (X : I → ℤ → Matrix S S ℤ) (Y : J → ℤ → Matrix S S ℤ)
    (hX : ∀ i, ModeHomogeneous energy h (X i))
    (hY : ∀ j, ModeHomogeneous energy h' (Y j)) :
    HasShiftedFactorizations energy H E s m L X Y := by
  classical
  refine ⟨fun v i out => multiplier L v.1.val * X i (firstExponent L s v.1) out.val v.2.val,
    fun v j input => Y j (secondExponent s v.1) v.2.val input.val,
    fun v i input => -(multiplier L v.1.val * (-1 : ℤ)^(m*m)) *
      X i (firstExponent L s v.1) v.2.val input.val,
    fun v j out => Y j (secondExponent s v.1) out.val v.2.val, ?_⟩
  intro i j out input
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  have hf {x : S} (hx : E+H+2*s < energy x) :
      Y j (secondExponent s a) x input.val = 0 := by
    by_contra hn
    have := hY j _ _ _ hn
    have := input.property
    simp only [secondExponent] at *
    omega
  have hr {x : S} (hx : E+H-2*s < energy x) :
      X i (firstExponent L s a) x input.val = 0 := by
    by_contra hn
    have := hX i _ _ _ hn
    have := input.property
    have := a.isLt
    simp only [firstExponent] at *
    omega
  rw [Matrix.mul_apply, Matrix.mul_apply, mul_sub,
    ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
  rw [sum_restrict energy _ (fun x hx => by rw [hf hx]; ring),
    sum_restrict energy _ (fun x hx => by rw [hr hx]; ring),
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

end Crossing

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_StateCount
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# State counts for the shifted crossing

Appendix B of *VP and VNP differ over every field* bounds the sizes of two
integral factorizations using different energy cutoffs. Energies here are
doubled, so a signed integer shift changes the cutoff by twice that integer.

We use the fermionic partition asymptotic from Khoruzhii's development, count
the finite-mode states, and evaluate the two dimension sequences and both
factorization bounds for the same shift.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

open Filter
open scoped Topology BigOperators
open Lemmata.FockCircuits (partitionSlice partitionDimension mem_partitionSlice fermionIntegral
  partitionDimension_zero cumulativeWeight)

private theorem card_partitionCutoff (k : ℕ) :
    (partitionCutoff k).card = cutoffCount k := by
  apply Finset.card_biUnion
  intro a _ b _ hab
  apply Finset.disjoint_left.mpr
  intro s hsa hsb
  exact hab ((mem_partitionSlice.mp hsa).symm.trans (mem_partitionSlice.mp hsb))

/-- The dimension bound for finite occupation states of doubled energy at most `k`. -/
theorem occupationCount_le (N k : ℕ) :
    Fintype.card {s : Occupation N // doubledEnergy s ≤ (k : ℤ)} ≤
      cutoffCount k := by
  rw [← card_partitionCutoff, ← Fintype.card_coe]
  exact Fintype.card_le_of_injective _ (forgetModeBound N k).injective

/-- Once modes below `k` are included, the entire partition cutoff occurs. -/
theorem occupationCount_eq (N k : ℕ) (hk : k ≤ N) :
    Fintype.card {s : Occupation N // doubledEnergy s ≤ (k : ℤ)} =
      cutoffCount k := by
  rw [← card_partitionCutoff, ← Fintype.card_coe]
  apply Fintype.card_of_bijective (f := forgetModeBound N k)
  refine ⟨(forgetModeBound N k).injective, ?_⟩
  intro s
  have hs := mem_partitionCutoff.mp s.property
  have hb (i : ℕ) (hi : i ∈ s.val) : i < N := by
    have hi' := Finset.single_le_sum (f := fun j : ℕ => 2*j+1) (fun j _ => Nat.zero_le _) hi
    change 2*i+1 ≤ Lemmata.FockCircuits.doubledEnergy s.val at hi'
    omega
  refine ⟨⟨s.val.attachFin hb, ?_⟩, ?_⟩
  · rw [← doubledEnergy_map_val, Finset.map_valEmbedding_attachFin]
    exact_mod_cast hs
  · exact Subtype.ext (Finset.map_valEmbedding_attachFin hb)

/-- A negative doubled-energy cutoff contains no states, including the vacuum. -/
theorem occupationCount_of_neg (N : ℕ) {B : ℤ} (hB : B < 0) :
    Fintype.card {s : Occupation N // doubledEnergy s ≤ B} = 0 := by
  apply Fintype.card_eq_zero_iff.mpr
  refine ⟨fun s => ?_⟩
  have h := s.property
  rw [← doubledEnergy_map_val] at h
  omega

end Crossing

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CrossingCard
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Dimensions of the two wires in the shifted crossing

The operator indices in Appendix B range over nonvacuum occupation states.
The sigma type used for the integral pairing separates these states by their
positive particle number. Counting that type removes exactly the vacuum.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

/-- The positive particle-number sectors together index exactly the cutoff count
minus the unique empty occupation state. This includes the zero-energy cutoff. -/
theorem crossingState_card (H : ℕ) :
    Fintype.card (Σ m : Fin H, EnergySector H (m.val + 1) H) = cutoffCount H - 1 := by
  classical
  have h := Fintype.card_congr ((Equiv.optionCongr
    ((boundedStateEquivSectors H).symm.trans (nonvacuumEquiv H).symm)).trans
    (Equiv.optionSubtypeNe (emptyOccupation H)))
  rw [Fintype.card_option, occupationCount_eq H H le_rfl] at h
  omega

open Lemmata.FockCircuits.FiniteIdentity (Index)

private theorem modeCutoff_card (N : ℕ) (B : ℤ) :
    Fintype.card (Cutoff (indexEnergy (N := N)) B) =
      Fintype.card (Cutoff (doubledEnergy (N := N)) B) := by
  symm
  let toIndex (s : Cutoff (doubledEnergy (N := N)) B) : Cutoff (indexEnergy (N := N)) B :=
    ⟨⟨s.1.map Fin.valEmbedding, Finset.mem_powerset.mpr (by
      intro i hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
      exact Finset.mem_range.mpr j.isLt)⟩, (doubledEnergy_map_val s.1).le.trans s.2⟩
  apply Fintype.card_of_bijective (f := toIndex)
  constructor
  · intro s t h
    exact Subtype.ext <| Finset.map_injective Fin.valEmbedding <| congrArg (fun p => p.val.val) h
  · intro p
    have h (i : ℕ) (hi : i ∈ p.val.val) : i < N :=
      Finset.mem_range.mp (Finset.mem_powerset.mp p.val.property hi)
    refine ⟨⟨p.val.val.attachFin h, ?_⟩, Subtype.ext <| Subtype.ext ?_⟩
    · rw [← doubledEnergy_map_val, Finset.map_valEmbedding_attachFin]
      exact p.property
    · exact Finset.map_valEmbedding_attachFin h

/-- Upper bound for the number of finite-mode matrix indices below an integer cutoff. -/
theorem modeCutoff_card_le (N : ℕ) (B : ℤ) :
    Fintype.card (Cutoff (fun p : Index N => (Lemmata.FockCircuits.doubledEnergy p.1 : ℤ)) B) ≤
      cutoffCount B.toNat := by
  rw [modeCutoff_card]
  by_cases h : 0 ≤ B
  · simpa only [Int.toNat_of_nonneg h] using occupationCount_le N B.toNat
  · rw [occupationCount_of_neg N (lt_of_not_ge h)]
    exact Nat.zero_le _

/-- A finite-mode matrix with at least `E` modes realizes every state at energy at most `E`. -/
theorem modeCutoff_card_eq (N E : ℕ) (h : E ≤ N) :
    Fintype.card (Cutoff (fun p : Index N => (Lemmata.FockCircuits.doubledEnergy p.1 : ℤ)) E) =
      cutoffCount E :=
  (modeCutoff_card N E).trans (occupationCount_eq N E h)

end Crossing

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ShiftedReadout
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Coefficient extraction for opposite-order products of energy-graded matrices.
The grades can be doubled fermionic energies, which are integers for all states. -/

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

open scoped BigOperators
open LaurentPolynomial

variable {R ι : Type*} [CommRing R]

private lemma monomial_coeff_product (c a b : R) (u v t : ℤ) :
    (C c * T u * ((C a * T v) * C b)).coeff t =
      if u + v = t then c * (a * b) else 0 := by
  have h : C c * T u * ((C a * T v) * C b) = C (c * (a * b)) * T (u + v) := by
    rw [map_mul, map_mul, T_add]
    ring
  rw [h, ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

private lemma binomial_laurent (d : ℕ) :
    (T (R := R) 2 - 1) ^ d =
      ∑ a : Fin (d + 1), C ((-1 : R) ^ (a : ℕ) * d.choose a) *
        T ((d - (a : ℕ) : ℕ) * (2 : ℤ)) := by
  classical
  rw [show T (R := R) 2 - 1 = -1 + T 2 by ring, add_pow]
  rw [Finset.sum_range]
  apply Finset.sum_congr rfl
  intro a _
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast, T_pow]
  ring

variable [Fintype ι]

/-- Read an arbitrary coefficient of the forward product, including its binomial multiplier. -/
theorem forward_coeff_any_energy (energy : ι → ℤ) (h t : ℤ) (A B : Matrix ι ι R)
    (d : ℕ) (i j : ι) :
    ((T (R := R) 2 - 1) ^ d * (energyField energy h A * B.map C) i j).coeff t =
      ∑ a : Fin (d + 1), (-1 : R) ^ (a : ℕ) * d.choose a *
        (let q := t + h - (d - (a : ℕ) : ℕ) * (2 : ℤ)
         (energyMode energy A q * energyMode energy B (energy i - energy j - q)) i j) := by
  classical
  rw [binomial_laurent, Finset.sum_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Matrix.mul_apply, Finset.mul_sum, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, Matrix.map_apply, energyField]
  apply Finset.sum_congr rfl
  intro k _
  rw [monomial_coeff_product]
  dsimp only [energyMode]
  split_ifs <;> first | (exfalso; omega) | ring

/-- Coefficient between states of the same energy. -/
theorem forward_coeff (energy : ι → ℤ) (h t : ℤ) (A B : Matrix ι ι R)
    (d : ℕ) (i j : ι) (hij : energy i = energy j) :
    ((T (R := R) 2 - 1) ^ d * (energyField energy h A * B.map C) i j).coeff t =
      ∑ a : Fin (d + 1), (-1 : R) ^ (a : ℕ) * d.choose a *
        (let q := t + h - (d - (a : ℕ) : ℕ) * (2 : ℤ)
         (energyMode energy A q * energyMode energy B (-q)) i j) := by
  simpa only [hij, sub_self, zero_sub] using forward_coeff_any_energy energy h t A B d i j

/-- Read the same Laurent coefficient with the two operators in reverse order. -/
theorem reverse_coeff_any_energy (energy : ι → ℤ) (h t : ℤ) (A B : Matrix ι ι R)
    (d : ℕ) (i j : ι) :
    ((T (R := R) 2 - 1) ^ d * (B.map C * energyField energy h A) i j).coeff t =
      ∑ a : Fin (d + 1), (-1 : R) ^ (a : ℕ) * d.choose a *
        (let q := t + h - (d - (a : ℕ) : ℕ) * (2 : ℤ)
         (energyMode energy B (energy i - energy j - q) * energyMode energy A q) i j) := by
  classical
  rw [binomial_laurent, Finset.sum_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Matrix.mul_apply, Finset.mul_sum, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, Matrix.map_apply, energyField]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_comm (C (B i k)) (C (A k j) * T _), monomial_coeff_product]
  dsimp only [energyMode]
  split_ifs <;> first | (exfalso; omega) | ring

/-- Coefficient between states of the same energy. -/
theorem reverse_coeff (energy : ι → ℤ) (h t : ℤ) (A B : Matrix ι ι R)
    (d : ℕ) (i j : ι) (hij : energy i = energy j) :
    ((T (R := R) 2 - 1) ^ d * (B.map C * energyField energy h A) i j).coeff t =
      ∑ a : Fin (d + 1), (-1 : R) ^ (a : ℕ) * d.choose a *
        (let q := t + h - (d - (a : ℕ) : ℕ) * (2 : ℤ)
         (energyMode energy B (-q) * energyMode energy A q) i j) := by
  simpa only [hij, sub_self, zero_sub] using reverse_coeff_any_energy energy h t A B d i j


/-- The product of two modes vanishes outside its total energy shift. -/
theorem modes_off_energy (energy : ι → ℤ) (A B : Matrix ι ι R)
    (r s : ℤ) (i j : ι) (hij : energy i - energy j ≠ r+s) :
    (energyMode energy A r * energyMode energy B s) i j = 0 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  dsimp only [energyMode]
  split_ifs <;> first | (exfalso; omega) | simp

/-- Opposite energy changes give zero on matrix entries of different energies. -/
theorem opposite_modes_off_energy (energy : ι → ℤ) (A B : Matrix ι ι R)
    (q : ℤ) (i j : ι) (hij : energy i ≠ energy j) :
    (energyMode energy A q * energyMode energy B (-q)) i j = 0 :=
  modes_off_energy energy A B q (-q) i j (by omega)

/-- With doubled energies and the paper's coefficient index `s`, the first order
raises the intermediate energy by `2 * s+hB-2*a` and the second order lowers it
by the same amount. Here `ε` is the sign in the supercommutator. -/
theorem shifted_supercommutator_readout (energy : ι → ℤ) (A B : Matrix ι ι R)
    (hA hB s : ℤ) (ε : R) (d : ℕ) (hd : 2 * (d : ℤ) + 2 = hA + hB)
    (i j : ι) (hij : energy i = energy j) :
    ((T (R := R) 2 - 1) ^ d * (energyField energy hA A * B.map C) i j).coeff (-2 * s - 2) -
      ε * ((T (R := R) 2 - 1) ^ d * (B.map C * energyField energy hA A) i j).coeff (-2 * s - 2) =
      ∑ a : Fin (d + 1), (-1 : R) ^ (a : ℕ) * d.choose a *
        (let q := 2 * s + hB - 2 * (a : ℕ)
         (energyMode energy A (-q) * energyMode energy B q) i j -
           ε * (energyMode energy B q * energyMode energy A (-q)) i j) := by
  rw [forward_coeff energy hA _ A B d i j hij, reverse_coeff energy hA _ A B d i j hij,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  have ha := a.isLt
  have hq : -2 * s - 2 + hA - (d - (a : ℕ) : ℕ) * (2 : ℤ) =
      -(2 * s + hB - 2 * (a : ℕ)) := by omega
  simp only [hq, neg_neg]
  ring

end Crossing

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ShiftedResidue
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Shifted fermionic residues

Appendix B, equation (B.1), of *VP and VNP differ over every field* extracts a
different coefficient for every shift. Khoruzhii's `weighted_matrix_residue`
computes the constant coefficient. Here the extra factor `T² - 1` clears every
matched pole. On a finite window of Laurent exponents the two resulting
Wick expansions agree, so the even coefficients of the original commutator
all equal its constant coefficient. Widening the mode cutoff permits any
integer shift. We use Khoruzhii's integer-valued doubled energies throughout.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

open LaurentPolynomial

/-- Multiplication by the Laurent binomial gives the difference of consecutive
coefficients of the same parity. -/
theorem coeff_T_two_sub_one_mul {R : Type*} [Ring R]
    (f : LaurentPolynomial R) (j : ℤ) :
    ((T 2 - 1) * f).coeff j = f.coeff (j - 2) - f.coeff j := by
  rw [sub_mul, one_mul, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, T,
    AddMonoidAlgebra.coeff_single_mul_apply, one_mul, neg_add_eq_sub]

/-- If the Laurent binomial clears the coefficients in a symmetric window, all
even coefficients of the original polynomial in that window equal its constant term. -/
theorem even_coeff_eq_zero_coeff {R : Type*} [Ring R]
    (f : LaurentPolynomial R) (B : ℤ)
    (h : ∀ j : ℤ, |j| ≤ B → ((T 2 - 1) * f).coeff j = 0)
    (k : ℤ) (hk : |2 * k| ≤ B) :
    f.coeff (2 * k) = f.coeff 0 := by
  have step (j : ℤ) (hj : -B ≤ j ∧ j ≤ B) : f.coeff (j - 2) = f.coeff j := by
    exact sub_eq_zero.mp ((coeff_T_two_sub_one_mul f j).symm.trans (h j (abs_le.mpr hj)))
  rw [abs_le] at hk
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [← step _ hk]
    have he : 2 * ((n : ℤ) + 1) - 2 = 2 * (n : ℤ) := by omega
    rw [he]
    exact ih (by omega)
  | pred n ih =>
    have hs := step (2 * -(n : ℤ)) (by omega)
    have he : 2 * (-(n : ℤ) - 1) = 2 * -(n : ℤ) - 2 := by omega
    rw [he, hs]
    exact ih (by omega)

end Crossing

set_option autoImplicit false

open scoped BigOperators
namespace Crossing

open Lemmata.FockCircuits Lemmata.FockCircuits.FiniteIdentity
variable (R : Type*) [CommRing R]

private theorem coeff_mul_shift (p : LaurentPolynomial R) (k : ℤ) :
    (p * LaurentPolynomial.T (-k)).coeff 0 = p.coeff k := by
  change (p * AddMonoidAlgebra.single (-k) (1 : R)).coeff 0 = p.coeff k
  simp only [AddMonoidAlgebra.coeff_mul_single_apply, neg_neg, zero_add, mul_one]

private theorem coeff_weighted_scalar (c : R) (s p v : LaurentPolynomial R) (k : ℤ) :
    (s * (LaurentPolynomial.C c * p) * v).coeff k = c * (s * p * v).coeff k := by
  have he : s * (LaurentPolynomial.C c * p) * v = LaurentPolynomial.C c * (s * p * v) := by ring
  rw [he, ← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.coeff_single_mul_apply]
  simp

private theorem shifted_replacements (L e K W w d : ℕ) (k : ℤ) (P : List (ℕ × ℕ))
    (hpole : poleSum P ≤ d) (hdegree : 2 * d + 2 = W + w)
    (hleft : pairedLeftWeight P ≤ w) (hright : pairedRightWeight P ≤ W)
    (hw : w ≤ W) (hcut : e + K + W ≤ 2 * L) (hk : -(K : ℤ) ≤ k ∧ k ≤ K)
    (v : LaurentPolynomial R)
    (hu : UpperBound R v ((e : ℤ) - (w - pairedLeftWeight P : ℕ)))
    (hl : LowerBound R v (-(e : ℤ) - (w - pairedLeftWeight P : ℕ))) :
    ((((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) ^ d *
        (P.map fun p => forwardTail R 0 L p.1 p.2).prod * v).coeff k =
      (((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) ^ (d - poleSum P) *
        (P.map (pairConstant R)).prod * v).coeff k) ∧
    ((((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) ^ d *
        (P.map fun p => reverseTail R 0 L p.1 p.2).prod * v).coeff k =
      (((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) ^ (d - poleSum P) *
        (P.map fun p => -pairConstant R p).prod * v).coeff k) := by
  have htu : UpperBound R (LaurentPolynomial.T (-k)) (-k) := by
    simpa using upperBound_monomial R 1 (-k) (-k) le_rfl
  have htl : LowerBound R (LaurentPolynomial.T (-k)) (-k) := by
    simpa using lowerBound_monomial R 1 (-k) (-k) le_rfl
  have hu' := upperBound_mono R (upperBound_mul R hu htu)
    (show (e : ℤ) - (w - pairedLeftWeight P : ℕ) + -k ≤
      (↑(e + K) : ℤ) - (w - pairedLeftWeight P : ℕ) by omega)
  have hl' := lowerBound_mono R (lowerBound_mul R hl htl)
    (show -(↑(e + K) : ℤ) - (w - pairedLeftWeight P : ℕ) ≤
      -(e : ℤ) - (w - pairedLeftWeight P : ℕ) + -k by omega)
  obtain ⟨hf, hr⟩ := cutoff_partial_replacements R L (e + K) W w d P hpole
    hdegree hleft hright hw hcut (v * LaurentPolynomial.T (-k)) hu' hl'
  rw [← mul_assoc _ v _, coeff_mul_shift, ← mul_assoc _ v _, coeff_mul_shift] at hf hr
  exact ⟨hf, hr⟩

private theorem forward_actualTerm_local (L K : ℕ) {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (A.map Sum.inl) (B.map Sum.inr)) (d : ℕ)
    (hdegree : 2 * d + 2 = sourceEnergy A + sourceEnergy B)
    (hw : sourceEnergy A ≤ sourceEnergy B) (I J : Finset ℕ)
    (hIJ : _root_.Lemmata.FockCircuits.doubledEnergy I = _root_.Lemmata.FockCircuits.doubledEnergy J)
    (hcut : _root_.Lemmata.FockCircuits.doubledEnergy I + K + sourceEnergy B + 2 ≤ 2 * L)
    (k : ℤ) (hk : -(K : ℤ) ≤ k ∧ k ≤ K) :
    (actualTerm R L (d + 1) t I J).coeff k = (commonTerm R L (d + 1) t I J).coeff k := by
  have hp : poleSum (orientedPairs t) ≤ d + 1 := by
    by_cases hempty : t.remaining = []
    · exact (forward_full_pole ht hempty d hdegree).le
    · exact Nat.le_succ_of_le (forward_partial_pole ht hempty d hdegree)
  have hleft := forward_left_conservation ht
  have hright := forward_right_conservation ht
  have hv := forward_partial_coefficient_bounds R L ht I J hIJ
  rw [actualTerm, forward_matching_coefficient R L ht, coeff_weighted_scalar,
    commonTerm, ite_eq_left hp, forward_common_coefficient R ht, coeff_weighted_scalar]
  exact congrArg (fun a : R => (t.sign : R) * a)
    (shifted_replacements R L (_root_.Lemmata.FockCircuits.doubledEnergy I) K (sourceEnergy B + 2)
      (sourceEnergy A) (d + 1) k (orientedPairs t) hp (by omega) (by omega)
      (by omega) (by omega) (by omega) hk _ hv.1 hv.2).1

private theorem reverse_actualTerm_local (L K : ℕ) {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (B.map Sum.inr) (A.map Sum.inl)) (d : ℕ)
    (hdegree : 2 * d + 2 = sourceEnergy A + sourceEnergy B)
    (hw : sourceEnergy A ≤ sourceEnergy B) (I J : Finset ℕ)
    (hIJ : _root_.Lemmata.FockCircuits.doubledEnergy I = _root_.Lemmata.FockCircuits.doubledEnergy J)
    (hcut : _root_.Lemmata.FockCircuits.doubledEnergy I + K + sourceEnergy B + 2 ≤ 2 * L)
    (k : ℤ) (hk : -(K : ℤ) ≤ k ∧ k ≤ K) :
    (actualTerm R L (d + 1) t I J).coeff k = (commonTerm R L (d + 1) t I J).coeff k := by
  have hp : poleSum (orientedPairs t) ≤ d + 1 := by
    by_cases hempty : t.remaining = []
    · exact (reverse_full_pole ht hempty d hdegree).le
    · exact Nat.le_succ_of_le (reverse_partial_pole ht hempty d hdegree)
  have hleft := reverse_left_conservation ht
  have hright := reverse_right_conservation ht
  have hv := reverse_partial_coefficient_bounds R L ht I J hIJ
  rw [actualTerm, reverse_matching_coefficient R L ht, coeff_weighted_scalar,
    commonTerm, ite_eq_left hp, reverse_common_coefficient R ht, coeff_weighted_scalar]
  exact congrArg (fun a : R => (t.sign : R) * a)
    (shifted_replacements R L (_root_.Lemmata.FockCircuits.doubledEnergy I) K (sourceEnergy B + 2)
      (sourceEnergy A) (d + 1) k (orientedPairs t) hp (by omega) (by omega)
      (by omega) (by omega) (by omega) hk _ hv.1 hv.2).2

/-- Extracting a Laurent coefficient commutes with the sum over Wick matchings. -/
private theorem wickCoeff_list_sum (P : List (LaurentPolynomial R)) (k : ℤ) :
    P.sum.coeff k = (P.map fun p => p.coeff k).sum := by
  induction P with
  | nil => simp
  | cons p P ih =>
    simp only [List.sum_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih, List.map_cons]

private theorem productPolynomial_coeff_of_terms (L d : ℕ) (A B : List SourceIndex)
    (I J : Finset ℕ) (k : ℤ)
    (h : ∀ t ∈ Matching.terms A B,
      (actualTerm R L d t I J).coeff k = (commonTerm R L d t I J).coeff k) :
    (productPolynomial R L d A B I J).coeff k =
      (((Matching.terms A B).map fun t => commonTerm R L d t I J).sum).coeff k := by
  rw [productPolynomial_eq_sum, wickCoeff_list_sum, wickCoeff_list_sum]
  simp only [List.map_map, Function.comp_def]
  exact congrArg List.sum (List.map_congr_left h)

/-- When the multiplier cancels every pole at a specified coefficient, the signed
commutator vanishes at that coefficient. The two products use opposite normal orders. -/
theorem weighted_matrix_locality_of_terms (L d : ℕ) (A B I J : Index L) (k : ℤ)
    (hforward : ∀ t ∈ Matching.terms (A.val.sort.map Sum.inl) (B.val.sort.map Sum.inr),
      (actualTerm R L d t I.val J.val).coeff k = (commonTerm R L d t I.val J.val).coeff k)
    (hreverse : ∀ t ∈ Matching.terms (B.val.sort.map Sum.inr) (A.val.sort.map Sum.inl),
      (actualTerm R L d t I.val J.val).coeff k = (commonTerm R L d t I.val J.val).coeff k) :
    ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
        (scaledMatrix R L A * constantMatrix R L B) I J).coeff k -
      ((-1 : ℤˣ) ^ (A.val.sort.length * B.val.sort.length)) •
        ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
          (constantMatrix R L B * scaledMatrix R L A) I J).coeff k = 0 := by
  let u : ℤˣ := (-1) ^ (A.val.sort.length * B.val.sort.length)
  have h : (productPolynomial R L d (A.val.sort.map Sum.inl) (B.val.sort.map Sum.inr)
      I.val J.val).coeff k = u • (productPolynomial R L d (B.val.sort.map Sum.inr)
      (A.val.sort.map Sum.inl) I.val J.val).coeff k := by
    rw [productPolynomial_coeff_of_terms R _ _ _ _ _ _ _ hforward,
      productPolynomial_coeff_of_terms R _ _ _ _ _ _ _ hreverse]
    simpa only [u, Units.smul_def, AddMonoidAlgebra.coeff_smul_apply] using
      congrArg (fun p : LaurentPolynomial R => p.coeff k)
        (common_sum_exchange R L d A.val.sort B.val.sort I.val J.val)
  rw [forward_productPolynomial_matrix, reverse_productPolynomial_matrix] at h
  have hC : (dualSign J.val : LaurentPolynomial R) = LaurentPolynomial.C (dualSign J.val : R) :=
    by simp
  rw [hC] at h
  simp only [← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.coeff_single_mul_apply,
    neg_zero, zero_add] at h
  let e : R := (dualSign J.val : R)
  have hs : e * e = 1 := by
    simpa only [e, Int.cast_mul, Int.cast_one] using
      congrArg (fun z : ℤ => (z : R)) (dualSign_mul_self J.val)
  let a := ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
    (scaledMatrix R L A * constantMatrix R L B) I J).coeff k
  let b := ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
    (constantMatrix R L B * scaledMatrix R L A) I J).coeff k
  change e * a = u • (e * b) at h
  change a - u • b = 0
  apply sub_eq_zero.mpr
  calc
    a = e * (e * a) := by rw [← mul_assoc, hs, one_mul]
    _ = e * (u • (e * b)) := by rw [h]
    _ = u • b := by
      simp only [Units.smul_def, zsmul_eq_mul]
      calc
        _ = (u : ℤ) * ((e * e) * b) := by ring
        _ = _ := by rw [hs, one_mul]

/-- The residue of the two ordered fermion fields at every even Laurent exponent in
the cutoff window. Exponent `2 * j` corresponds to the bivariate coefficient with
paper shift `s = -j-1`. -/
theorem shifted_weighted_matrix_residue (L K : ℕ) (A B I J : Index L) (d : ℕ)
    (hdegree : 2 * d + 2 = sourceEnergy A.val.sort + sourceEnergy B.val.sort)
    (hw : sourceEnergy A.val.sort ≤ sourceEnergy B.val.sort)
    (hIJ : _root_.Lemmata.FockCircuits.doubledEnergy I.val = _root_.Lemmata.FockCircuits.doubledEnergy J.val)
    (hcut : _root_.Lemmata.FockCircuits.doubledEnergy I.val + K + sourceEnergy B.val.sort + 2 ≤ 2 * L)
    (j : ℤ) (hj : |2 * j| ≤ K) :
    ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
        (scaledMatrix R L A * constantMatrix R L B) I J).coeff (2 * j) -
      ((-1 : ℤˣ) ^ (A.val.sort.length * B.val.sort.length)) •
        ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
          (constantMatrix R L B * scaledMatrix R L A) I J).coeff (2 * j) =
      (if I = J then (1 : R) else 0) * matrix R L (Pi.single A 1) ⟨∅, by simp⟩ B := by
  let x := (scaledMatrix R L A * constantMatrix R L B) I J
  let y := (constantMatrix R L B * scaledMatrix R L A) I J
  let u : ℤˣ := (-1 : ℤˣ) ^ (A.val.sort.length * B.val.sort.length)
  let t := LaurentPolynomial.T (R := R) 2 - 1
  let f (a : ℕ) := t ^ a * x - LaurentPolynomial.C ((u : ℤ) : R) * (t ^ a * y)
  have hcoeff (a : ℕ) (k : ℤ) :
      (f a).coeff k = (t ^ a * x).coeff k - u • (t ^ a * y).coeff k := by
    simp only [f, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, ← LaurentPolynomial.single_eq_C,
      AddMonoidAlgebra.coeff_single_mul_apply, neg_zero, zero_add, Units.smul_def, zsmul_eq_mul]
  have hmul : t * f d = f (d + 1) := by
    dsimp only [f]
    rw [pow_succ]
    ring
  have hlocal (k : ℤ) (hk : |k| ≤ K) : (t * f d).coeff k = 0 := by
    rw [hmul, hcoeff]
    apply weighted_matrix_locality_of_terms R L (d + 1) A B I J k
    · intro m hm
      exact forward_actualTerm_local R L K hm d hdegree hw I.val J.val hIJ hcut k (abs_le.mp hk)
    · intro m hm
      exact reverse_actualTerm_local R L K hm d hdegree hw I.val J.val hIJ hcut k (abs_le.mp hk)
  have he := VPVNP.Crossing.even_coeff_eq_zero_coeff (f d) (K : ℤ) hlocal j hj
  rw [hcoeff, hcoeff] at he
  exact he.trans (weighted_matrix_residue R L A B I J d hdegree hw hIJ (by omega))

end Crossing

open Lemmata.FockCircuits
open Lemmata.FockCircuits.FiniteIdentity
namespace Crossing

private lemma map_terms {α β : Type*} (f : α → β) (A B : List α) :
    (Matching.terms A B).map (mapTerm f) = Matching.terms (A.map f) (B.map f) := by
  induction A generalizing B with
  | nil => simp [Matching.terms, mapTerm]
  | cons a A ih =>
    simp only [List.map_cons, Matching.terms, List.map_append, List.map_map,
      List.map_flatten, List.map_ofFn]
    congr 1
    · rw [← ih]
      simp only [List.map_map]
      rfl
    · apply congrArg List.flatten
      rw [List.ofFn_congr (List.length_map (f := f) (as := B)).symm]
      apply congrArg List.ofFn
      funext j
      simp only [Function.comp_def, Fin.val_cast, List.map_map, List.eraseIdx_map,
        ← ih, Fin.getElem_fin, List.getElem_map, List.length_map]
      rfl

private theorem reverseFullSum_eq_swapped (R : Type*) [CommRing R] (A B : List ℕ) :
    reverseFullSum R A B =
      fullMatchingSum R
        (Matching.crossGamma R fun m n => (Fock.contractionCoefficient m n : R))
        (Matching.terms (B.map Sum.inl) (A.map Sum.inr)) := by
  let flip : SourceIndex → SourceIndex := Sum.elim Sum.inr Sum.inl
  have h := map_terms flip (B.map Sum.inr) (A.map Sum.inl)
  have hB : (B.map Sum.inr).map flip = B.map Sum.inl := by simp [flip, List.map_map]
  have hA : (A.map Sum.inl).map flip = A.map Sum.inr := by simp [flip, List.map_map]
  rw [hB, hA] at h
  rw [reverseFullSum, ← h, fullMatchingSum, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  simp only [Function.comp_def, mapTerm, List.map_eq_nil_iff]
  split_ifs
  · unfold Matching.coefficient
    congr 1
    unfold orientedPairs
    simp only [List.map_map]
    apply congrArg List.prod
    apply List.map_congr_left
    intro p hp
    obtain ⟨hl, hr⟩ := Matching.pair_mem_sources ht hp
    obtain ⟨n, _, hn⟩ := List.mem_map.mp hl
    obtain ⟨m, _, hm⟩ := List.mem_map.mp hr
    have he : p = (Sum.inr n, Sum.inl m) := Prod.ext hn.symm hm.symm
    rw [he]
    rfl
  · rfl

/-- Transposing the two operator-source labels gives the sign from reflecting
the variable difference and exchanging the two fermionic blocks. -/
theorem matrix_vacuum_exchange (R : Type*) [CommRing R] (L : ℕ) (A B : Index L) (d : ℕ)
    (hd : 2 * d + 2 = sourceEnergy A.val.sort + sourceEnergy B.val.sort) :
    matrix R L (Pi.single A 1) ⟨∅, by simp⟩ B =
      ((-1 : ℤˣ) ^ (A.val.sort.length * B.val.sort.length)) •
        ((-1 : R) ^ (d + 1) * matrix R L (Pi.single B 1) ⟨∅, by simp⟩ A) := by
  rw [matrix_single_vacuum_eq_fullMatchingSum, matrix_single_vacuum_eq_fullMatchingSum,
    fullMatchingSum_exchange R _ _ d hd, reverse_fullMatchingSum R _ _ d hd,
    reverseFullSum_eq_swapped]

end Crossing

namespace Crossing

open Lemmata.FockCircuits Lemmata.FockCircuits.FiniteIdentity

variable (R : Type*) [CommRing R]

section
open LaurentPolynomial

/-- Inverting the Laurent variable reflects the pole-clearing multiplier. -/
private theorem invert_multiplier (d : ℕ) :
    invert ((T (R := R) 2 - 1) ^ d) = (-1) ^ d * T (-(2 * (d : ℤ))) * (T 2 - 1) ^ d := by
  have ht : T (R := R) (-2) * T 2 = 1 := by rw [← T_add]; norm_num
  have h : T (R := R) (-2) - 1 = -1 * T (-2) * (T 2 - 1) := by
    rw [neg_one_mul, neg_mul, mul_sub, mul_one, ht]
    ring
  simp only [map_pow, map_sub, invert_T, map_one]
  rw [h, mul_pow, mul_pow, T_pow]
  congr 2
  ring_nf

private theorem shift_coeff (f : LaurentPolynomial R) (n j : ℤ) :
    (T n * f).coeff j = f.coeff (j - n) := by
  rw [T, AddMonoidAlgebra.coeff_single_mul_apply]
  simp [sub_eq_add_neg, add_comm]

/-- For equal external energy, the Laurent powers of the two fields in a matrix-product
entry add to minus the sum of the two source energies. Swapping the source whose Laurent
variable is recorded reflects the index about `-1`. -/
private theorem reflected_term (w W x y : ℤ) (d : ℕ) (s : ℤ) (v : R)
    (hd : 2 * (d : ℤ) + 2 = w + W) (hxy : x + y = -(w + W)) :
    ((T (R := R) 2 - 1) ^ d * (C v * T x)).coeff (2*s) =
      (-1) ^ d * ((T (R := R) 2 - 1) ^ d * (C v * T y)).coeff (-2*s-2) := by
  have h := invert_multiplier (R := R) d
  have ht : T (R := R) (-(2*(d:ℤ))) * T (-y) = T 2 * T x := by
    rw [← T_add, ← T_add]
    congr 1
    omega
  have he : invert ((T (R := R) 2 - 1) ^ d * (C v * T y)) =
      C ((-1 : R) ^ d) * (T 2 * ((T 2 - 1) ^ d * (C v * T x))) := by
    simp only [map_mul, h, invert_C, invert_T]
    rw [map_pow, map_neg, map_one]
    calc
      _ = (-1) ^ d * ((T (R := R) 2 - 1) ^ d * C v) *
          (T (-(2*(d:ℤ))) * T (-y)) := by ring
      _ = _ := by rw [ht]; ring
  have hec := congrArg (fun f : LaurentPolynomial R => f.coeff (2*s+2)) he
  simp only [invert_apply, ← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.coeff_single_mul_apply,
    neg_zero, zero_add, shift_coeff] at hec
  rw [show -(2 * s + 2) = -2*s - 2 by ring, add_sub_cancel_right] at hec
  simp only [LaurentPolynomial.single_eq_C] at hec
  have hs : (-1 : R) ^ d * (-1) ^ d = 1 := by rw [← mul_pow]; simp
  rw [hec, ← mul_assoc ((-1 : R) ^ d), hs, one_mul]


end
private theorem reflect_mode_mul_constant (c c' : R) (e : ℤ) :
    (LaurentPolynomial.C c * LaurentPolynomial.T (R := R) e) * LaurentPolynomial.C c' =
      LaurentPolynomial.C (c*c') * LaurentPolynomial.T e := by
  rw [map_mul]
  ring

private theorem reflect_constant_mul_mode (c c' : R) (e : ℤ) :
    LaurentPolynomial.C c * (LaurentPolynomial.C c' * LaurentPolynomial.T (R := R) e) =
      LaurentPolynomial.C (c*c') * LaurentPolynomial.T e := by
  rw [map_mul, mul_assoc]



/-- Switching the field that carries the Laurent variable reflects the selected
coefficient and interchanges the two ordered products. -/
private theorem forward_matrix_reflect (L d : ℕ) (A B I J : Index L) (j : ℤ)
    (hd : 2 * d + 2 = _root_.Lemmata.FockCircuits.doubledEnergy A.val + _root_.Lemmata.FockCircuits.doubledEnergy B.val)
    (hIJ : _root_.Lemmata.FockCircuits.doubledEnergy I.val = _root_.Lemmata.FockCircuits.doubledEnergy J.val) :
    ((LaurentPolynomial.T (R := R) 2 - 1) ^ d * (scaledMatrix R L A * constantMatrix R L B) I J).coeff (2 * j) =
      (-1) ^ d * ((LaurentPolynomial.T (R := R) 2 - 1) ^ d * (constantMatrix R L A * scaledMatrix R L B) I J).coeff (-2 * j - 2) := by
  classical
  simp only [Matrix.mul_apply, Finset.mul_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    scaledMatrix_eq_monomial, constantMatrix, reflect_mode_mul_constant, reflect_constant_mul_mode]
  apply Finset.sum_congr rfl
  intro K _
  exact reflected_term R (_root_.Lemmata.FockCircuits.doubledEnergy A.val) (_root_.Lemmata.FockCircuits.doubledEnergy B.val) _ _ d j _ (by omega) (by omega)

private theorem reverse_matrix_reflect (L d : ℕ) (A B I J : Index L) (j : ℤ)
    (hd : 2 * d + 2 = _root_.Lemmata.FockCircuits.doubledEnergy A.val + _root_.Lemmata.FockCircuits.doubledEnergy B.val)
    (hIJ : _root_.Lemmata.FockCircuits.doubledEnergy I.val = _root_.Lemmata.FockCircuits.doubledEnergy J.val) :
    ((LaurentPolynomial.T (R := R) 2 - 1) ^ d * (constantMatrix R L B * scaledMatrix R L A) I J).coeff (2 * j) =
      (-1) ^ d * ((LaurentPolynomial.T (R := R) 2 - 1) ^ d * (scaledMatrix R L B * constantMatrix R L A) I J).coeff (-2 * j - 2) := by
  classical
  simp only [Matrix.mul_apply, Finset.mul_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    scaledMatrix_eq_monomial, constantMatrix, reflect_mode_mul_constant, reflect_constant_mul_mode]
  apply Finset.sum_congr rfl
  intro K _
  exact reflected_term R (_root_.Lemmata.FockCircuits.doubledEnergy A.val) (_root_.Lemmata.FockCircuits.doubledEnergy B.val) _ _ d j _ (by omega) (by omega)

/-- The Laurent coefficient of the signed commutator at `2j` in orientation `(A,B)`
is the coefficient at `2(-j - 1)` in the opposite orientation, up to the explicit sign. -/
theorem commutator_reflect (L d : ℕ) (A B I J : Index L) (j : ℤ)
    (hd : 2 * d + 2 = sourceEnergy A.val.sort + sourceEnergy B.val.sort)
    (hIJ : _root_.Lemmata.FockCircuits.doubledEnergy I.val = _root_.Lemmata.FockCircuits.doubledEnergy J.val) :
    ((LaurentPolynomial.T (R := R) 2 - 1) ^ d * (scaledMatrix R L A * constantMatrix R L B) I J).coeff (2 * j) -
      ((-1 : ℤˣ) ^ (A.val.sort.length * B.val.sort.length)) •
        ((LaurentPolynomial.T (R := R) 2 - 1) ^ d * (constantMatrix R L B * scaledMatrix R L A) I J).coeff (2 * j) =
      -(((-1 : ℤˣ) ^ (A.val.sort.length * B.val.sort.length)) • ((-1 : R) ^ d)) *
      (((LaurentPolynomial.T (R := R) 2 - 1) ^ d * (scaledMatrix R L B * constantMatrix R L A) I J).coeff (2 * (-j - 1)) -
        ((-1 : ℤˣ) ^ (B.val.sort.length * A.val.sort.length)) •
          ((LaurentPolynomial.T (R := R) 2 - 1) ^ d * (constantMatrix R L A * scaledMatrix R L B) I J).coeff (2 * (-j - 1))) := by
  rw [sourceEnergy_sort, sourceEnergy_sort] at hd
  rw [forward_matrix_reflect R L d A B I J j hd hIJ, reverse_matrix_reflect R L d A B I J j hd hIJ,
    show 2 * (-j - 1) = -2 * j - 2 by ring, Nat.mul_comm (B.val.sort (· ≤ ·)).length (A.val.sort (· ≤ ·)).length]
  simp only [Units.smul_def, zsmul_eq_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
    Int.cast_pow, Int.cast_neg, Int.cast_one]
  generalize ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
    (scaledMatrix R L B * constantMatrix R L A) I J).coeff (-2 * j - 2) = a
  generalize ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
    (constantMatrix R L A * scaledMatrix R L B) I J).coeff (-2 * j - 2) = b
  generalize (A.val.sort (· ≤ ·)).length * (B.val.sort (· ≤ ·)).length = n
  have hs : (-1 : R)^n * (-1)^n = 1 := by rw [← mul_pow]; simp
  linear_combination (-1 : R) ^ d * b * (Eq.symm hs)


/-- The shifted coefficient identity in both orientations of the input blocks. A single
cutoff suffices for exponent `2 * j` and its reflected exponent `2 * (-j - 1)`. -/
theorem shifted_weighted_matrix_residue_all (L K : ℕ) (A B I J : Index L) (d : ℕ)
    (hd : 2 * d + 2 = sourceEnergy A.val.sort + sourceEnergy B.val.sort)
    (hIJ : _root_.Lemmata.FockCircuits.doubledEnergy I.val = _root_.Lemmata.FockCircuits.doubledEnergy J.val)
    (hcut : _root_.Lemmata.FockCircuits.doubledEnergy I.val + K + max (sourceEnergy A.val.sort) (sourceEnergy B.val.sort) + 4 ≤ 2 * L)
    (j : ℤ) (hj : |2 * j| ≤ K) :
    ((LaurentPolynomial.T (R := R) 2 - 1) ^ d * (scaledMatrix R L A * constantMatrix R L B) I J).coeff (2 * j) -
      ((-1 : ℤˣ) ^ (A.val.sort.length * B.val.sort.length)) •
        ((LaurentPolynomial.T (R := R) 2 - 1) ^ d * (constantMatrix R L B * scaledMatrix R L A) I J).coeff (2 * j) =
      (if I = J then (1 : R) else 0) * matrix R L (Pi.single A 1) ⟨∅, by simp⟩ B := by
  by_cases h : sourceEnergy A.val.sort ≤ sourceEnergy B.val.sort
  · exact shifted_weighted_matrix_residue R L K A B I J d hd h hIJ (by omega) j hj
  rw [commutator_reflect R L d A B I J j hd hIJ]
  have hba : 2 * d + 2 = sourceEnergy B.val.sort + sourceEnergy A.val.sort := by omega
  have hj' : |2 * (-j - 1)| ≤ (K+2 : ℕ) := by
    have := abs_le.mp hj
    exact abs_le.mpr (by omega)
  rw [shifted_weighted_matrix_residue R L (K + 2) B A I J d hba (by omega) hIJ (by omega) (-j - 1) hj',
    VPVNP.Crossing.matrix_vacuum_exchange R L A B d hd]
  simp only [Units.smul_def, zsmul_eq_mul, pow_succ (-1 : R) d]
  ring

end Crossing

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ShiftedModeIdentity
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Matrix identity for shifted fermionic crossing

Each summand in the coefficient extracted in Appendix B is the product of
two finite matrices supported on opposite energy shifts. We recover these
matrices from the shifted residue, with one summand for each term of
`(z - w)^d`. The result is valid also between states of unequal energy.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

open Lemmata.FockCircuits Lemmata.FockCircuits.FiniteIdentity
open scoped BigOperators
open LaurentPolynomial

variable (R : Type*) [CommRing R]

/-- Opposite-order fermionic modes recover the vacuum pairing times the
identity matrix, at any shift inside the enlarged cutoff. -/
theorem shifted_operator_identity (L K : ℕ) (A B I J : Index L) (d : ℕ) (s : ℤ)
    (hd : 2 * d + 2 = sourceEnergy A.val.sort + sourceEnergy B.val.sort)
    (hcut : _root_.Lemmata.FockCircuits.doubledEnergy J.val + K + max (sourceEnergy A.val.sort) (sourceEnergy B.val.sort) + 4 ≤ 2 * L)
    (hs : |-2 * s - 2| ≤ K) :
    (∑ a : Fin (d + 1), (-1 : R) ^ (a : ℕ) * d.choose a *
      (let q := 2 * s + (_root_.Lemmata.FockCircuits.doubledEnergy B.val : ℤ) - 2 * (a : ℕ)
       (diagonal R L (-q) (Pi.single A 1) * diagonal R L q (Pi.single B 1)) I J -
         (-1 : R) ^ (A.val.sort.length * B.val.sort.length) *
           (diagonal R L q (Pi.single B 1) * diagonal R L (-q) (Pi.single A 1)) I J)) =
      (if I = J then (1 : R) else 0) * matrix R L (Pi.single A 1) ⟨∅, by simp⟩ B := by
  let energy : Index L → ℤ := fun i => _root_.Lemmata.FockCircuits.doubledEnergy i.val
  let aMat := matrix R L (Pi.single A 1)
  let bMat := matrix R L (Pi.single B 1)
  have hA : energyField energy (_root_.Lemmata.FockCircuits.doubledEnergy A.val) aMat = scaledMatrix R L A := by
    apply Matrix.ext
    intro i j
    exact (scaledMatrix_eq_monomial R L A i j).symm
  have hB : bMat.map C = constantMatrix R L B := rfl
  by_cases hij : _root_.Lemmata.FockCircuits.doubledEnergy I.val = _root_.Lemmata.FockCircuits.doubledEnergy J.val
  · have hgrade : energy I = energy J := congrArg Nat.cast hij
    have hdegree : 2 * (d : ℤ) + 2 = (_root_.Lemmata.FockCircuits.doubledEnergy A.val : ℤ) + _root_.Lemmata.FockCircuits.doubledEnergy B.val := by
      simp only [sourceEnergy_sort] at hd
      omega
    have readout := shifted_supercommutator_readout energy aMat bMat
      (_root_.Lemmata.FockCircuits.doubledEnergy A.val) (_root_.Lemmata.FockCircuits.doubledEnergy B.val) s
      ((-1 : R) ^ (A.val.sort.length * B.val.sort.length)) d hdegree I J hgrade
    rw [hA, hB] at readout
    have hidx : 2 * (-s - 1) = -2 * s - 2 := by ring
    have hres := shifted_weighted_matrix_residue_all R L K A B I J d hd hij
      (by omega) (-s - 1) (hidx ▸ hs)
    rw [hidx] at hres
    apply readout.symm.trans
    simpa only [Units.smul_def, zsmul_eq_mul, Units.val_pow_eq_pow_val,
      Units.val_neg, Units.val_one, Int.cast_pow, Int.cast_neg, Int.cast_one] using hres
  · have hne : I ≠ J := fun e => hij (congrArg (fun x : Index L => _root_.Lemmata.FockCircuits.doubledEnergy x.val) e)
    have hgrade : energy I ≠ energy J := by dsimp [energy]; omega
    simp only [hne, ↓reduceIte, zero_mul]
    apply Finset.sum_eq_zero
    intro a _
    let q : ℤ := 2 * s + (_root_.Lemmata.FockCircuits.doubledEnergy B.val : ℤ) - 2 * (a : ℕ)
    have hforward := opposite_modes_off_energy energy aMat bMat (-q) I J hgrade
    have hreverse := opposite_modes_off_energy energy bMat aMat q I J hgrade
    rw [neg_neg] at hforward
    change _ * ((energyMode energy aMat (-q) * energyMode energy bMat q) I J -
      _ * (energyMode energy bMat q * energyMode energy aMat (-q)) I J) = _
    rw [hforward, hreverse, mul_zero, sub_zero, mul_zero]

end Crossing

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ShiftedBlockCuts
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From shifted Fock modes to the two crossing factorizations

The tensor in a fixed source block is its integral vacuum pairing times the
Kronecker delta on the exterior-state indices. Its two summands factor through
energy cutoffs differing by twice the coefficient shift in doubled-energy units.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

open scoped BigOperators

variable {S I J : Type*} [Fintype S]

omit [Fintype S] in
/-- A matrix entry in its energy-difference diagonal has exactly the specified
change of energy, including for negative shifts. -/
private theorem homogeneous_energyMode (energy : S → ℤ) (A : Matrix S S ℤ) (h : ℤ) :
    ModeHomogeneous energy h (fun b => energyMode energy A (2 * b + h)) := by
  intro b out input hn
  by_cases he : energy out - energy input = 2 * b + h
  · omega
  · exact (hn (by simp [energyMode, he])).elim

/-- Apply the two finite cut bounds to an energy-mode residue identity. -/
theorem shiftedBlockCuts_of_modes [DecidableEq S] (energy : S → ℤ)
    (h h' H E s : ℤ) (m d : ℕ) (hdeg : 2 * (d : ℤ) + 2 = h + h')
    (hh : h ≤ H) (hh' : h' ≤ H) (X : I → Matrix S S ℤ)
    (Y : J → Matrix S S ℤ) (C : I → J → ℤ)
    (hres : ∀ i j (out input : Cutoff energy E),
      (∑ a : Fin (d + 1), multiplier d a.val *
        (let q := 2 * s + h' - 2 * (a : ℕ)
         (energyMode energy (X i) (-q) * energyMode energy (Y j) q) out.val input.val -
           (-1 : ℤ) ^ (m * m) *
             (energyMode energy (Y j) q * energyMode energy (X i) (-q)) out.val input.val)) =
          C i j * (if out = input then 1 else 0)) :
    ShiftedBlockCuts energy H E s d C := by
  obtain ⟨p, q, r, t, hf⟩ := shiftedBlockFactorization energy h h' H E s m d
    (by omega) hh hh' (fun i b => energyMode energy (X i) (2 * b + h))
    (fun j b => energyMode energy (Y j) (2 * b + h'))
    (fun i => homogeneous_energyMode _ _ _) (fun j => homogeneous_energyMode _ _ _)
  refine ⟨p, q, r, t, ?_⟩
  intro i j out input
  rw [← hf i j out input, ← hres i j out input]
  apply Finset.sum_congr rfl
  intro a _
  dsimp only
  have hfirst : 2 * firstExponent d s a + h = -(2 * s + h' - 2 * (a : ℕ)) := by
    unfold firstExponent
    omega
  have hsecond : 2 * secondExponent s a + h' = 2 * s + h' - 2 * (a : ℕ) := by
    unfold secondExponent
    omega
  rw [hfirst, hsecond]

open Lemmata.FockCircuits.FiniteIdentity

/-- The integral block tensor from the finite exterior-algebra operators in Appendix B.
All terminal states in the energy cutoff are included. -/
theorem fock_block_cuts (L K H E h h' m d : ℕ) (s : ℤ)
    (A : I → Index L) (B : J → Index L)
    (hA : ∀ i, Lemmata.FockCircuits.doubledEnergy (A i).val = h)
    (hB : ∀ j, Lemmata.FockCircuits.doubledEnergy (B j).val = h')
    (hcA : ∀ i, (A i).val.card = m) (hcB : ∀ j, (B j).val.card = m)
    (hd : 2 * d + 2 = h + h') (hh : h ≤ H) (hh' : h' ≤ H)
    (hcut : E + K + H + 4 ≤ 2 * L) (hs : |2 * (-s - 1)| ≤ K) :
    ShiftedBlockCuts (fun x : Index L => (Lemmata.FockCircuits.doubledEnergy x.val : ℤ))
      H E s d (fun i j => matrix ℤ L (Pi.single (A i) 1) ⟨∅, by simp⟩ (B j)) := by
  let energy : Index L → ℤ := fun x => Lemmata.FockCircuits.doubledEnergy x.val
  apply shiftedBlockCuts_of_modes energy h h' H E s m d (by omega) (by omega) (by omega)
    (fun i => matrix ℤ L (Pi.single (A i) 1)) (fun j => matrix ℤ L (Pi.single (B j) 1))
  intro i j out input
  have hin : Lemmata.FockCircuits.doubledEnergy input.val.val ≤ E := by
    have he : (Lemmata.FockCircuits.doubledEnergy input.val.val : ℤ) ≤ E := input.property
    exact_mod_cast he
  have hres := shifted_operator_identity ℤ L K (A i) (B j) out.val input.val d s
    (by simpa only [sourceEnergy_sort, hA, hB] using hd)
    (by simp only [sourceEnergy_sort, hA, hB]; omega)
    (by rwa [show -2 * s - 2 = 2 * (-s - 1) by ring])
  have hdiag (U : Index L) (b : ℤ) : diagonal ℤ L b (Pi.single U 1) =
      energyMode energy (matrix ℤ L (Pi.single U 1)) b := rfl
  rw [mul_comm (matrix _ _ _ _ _)]
  simpa only [Finset.length_sort, hcA, hcB, hB, multiplier, hdiag, Subtype.val_inj] using hres

end Crossing

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_VacuumPairing
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
attribute [-simp] _root_.Lemmata.FockCircuits.Fock.augmentation_createVector _root_.Lemmata.FockCircuits.Fock.augmentation_ι _root_.Lemmata.FockCircuits.Fock.contractionLinear_apply _root_.Lemmata.FockCircuits.Fock.creationLinear_apply _root_.Lemmata.FockCircuits.Fock.normalPair_one _root_.Lemmata.FockCircuits.Matching.evaluate_cons _root_.Lemmata.FockCircuits.Matching.evaluate_nil _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Vacuum pairing in the shifted crossing

The empty-output matrix entry of the finite fermion field is the signed
Pascal minor in Appendix B. Coordinates of exterior products give the
determinant, and the energy-sector enumeration gives the same pairing as the
unimodularity calculation.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

variable {R M I : Type*} [CommRing R] [AddCommGroup M] [Module R M] [LinearOrder I]
  {n : ℕ}

/-- The coordinate of a wedge on an ordered set of modes is a determinant. -/
private theorem wedge_coefficient_det (b : Module.Basis I R M)
    (B : Set.powersetCard I n) (v : Fin n → M) :
    b.ExteriorAlgebra.repr (ExteriorAlgebra.ιMulti R n v) B.val =
      (Matrix.of fun i j ↦ b.repr (v i) (B.val.orderEmbOfFin B.prop j)).det := by
  classical
  have h : (b.ExteriorAlgebra.coord B.val).comp (⋀[R]^n M).subtype =
      (b.exteriorPower n).coord B := by
    apply (b.exteriorPower n).ext
    intro C
    rw [LinearMap.comp_apply, Submodule.subtype_apply, ← ExteriorAlgebra.basis_eq_coe_basis]
    simp only [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
      Subtype.ext_iff]
  change ((b.ExteriorAlgebra.coord B.val).comp (⋀[R]^n M).subtype)
      (exteriorPower.ιMulti R n v) = _
  rw [h, exteriorPower.basis_coord, exteriorPower.ιMultiDual_apply_ιMulti]
  rfl

/-- A homogeneous wedge has no coordinate in another occupation degree. -/
private theorem wedge_coefficient_eq_zero_of_card_ne (b : Module.Basis I R M)
    (B : Finset I) (v : Fin n → M) (hB : B.card ≠ n) :
    b.ExteriorAlgebra.repr (ExteriorAlgebra.ιMulti R n v) B = 0 := by
  classical
  have h : (b.ExteriorAlgebra.coord B).comp (⋀[R]^n M).subtype = 0 := by
    apply (b.exteriorPower n).ext
    intro C
    rw [LinearMap.comp_apply, Submodule.subtype_apply, ← ExteriorAlgebra.basis_eq_coe_basis,
      Module.Basis.coord_apply, Module.Basis.repr_self, LinearMap.zero_apply]
    exact Finsupp.single_eq_of_ne (fun h ↦ hB (h ▸ C.prop))
  exact LinearMap.congr_fun h (exteriorPower.ιMulti R n v)

open Lemmata.FockCircuits Lemmata.FockCircuits.FiniteIdentity
open Set.powersetCard
open scoped BigOperators

/-- At the empty output only deletion modes contribute, in increasing source order. -/
private theorem rightProjection_kernel_single_one (R : Type*) [CommRing R] (L : ℕ) (A : Index L) :
    rightProjection R (kernel R L (Pi.single A 1)) =
      ExteriorAlgebra.ιMulti R A.val.card (fun i => finiteVector R L
        (fun k => (negativeCoefficient (A.val.orderEmbOfFin rfl i) k : R))) := by
  classical
  rw [kernel, realize_single, one_smul, map_mul, rightProjection_kernel, mul_one]
  change ExteriorAlgebra.map (rightParticle R)
    (ExteriorAlgebra.map (substitution R L)
      ((Finsupp.basisSingleOne : Module.Basis ℕ R (OneParticle R)).ExteriorAlgebra A.val)) = _
  rw [ExteriorAlgebra.basis_apply_ofCard (n := A.val.card) _ rfl]
  unfold ExteriorAlgebra.ιMulti_family
  rw [ExteriorAlgebra.map_apply_ιMulti, ExteriorAlgebra.map_apply_ιMulti]
  congr 1
  funext i
  simp [Function.comp_def, Set.powersetCard.ofFinEmbEquiv_symm_apply]

/-- The vacuum matrix entry on an equal-cardinality sector is the signed
minor of the divided-derivative contraction matrix in Appendix B. -/
theorem vacuum_matrix_det (R : Type*) [CommRing R] {L : ℕ} (A B : Index L)
    (h : B.val.card = A.val.card) :
    matrix R L (Pi.single A 1) ⟨∅, by simp⟩ B =
      (dualSign B.val : R) *
        (Matrix.of fun i j : Fin A.val.card =>
          (negativeCoefficient (A.val.orderEmbOfFin rfl i) (B.val.orderEmbOfFin h j) : R)).det := by
  classical
  change (dualSign B.val : R) * (colourBasis R).repr _ (colourIndex ∅ B.val) = _
  rw [← rightProjection_coefficient, rightProjection_kernel_single_one]
  have coeff := wedge_coefficient_det (Finsupp.basisSingleOne : Module.Basis ℕ R (OneParticle R))
    (Set.powersetCard.ofCard h)
    (fun i => finiteVector R L (fun k => (negativeCoefficient (A.val.orderEmbOfFin rfl i) k : R)))
  rw [show (Fock.basis R).repr _ B.val = _ from coeff]
  congr 2
  ext i j
  change finiteVector R L _ (B.val.orderEmbOfFin h j) = _
  exact finiteVector_apply R L _ ⟨_, Finset.mem_range.mp ((Finset.mem_powerset.mp B.property)
    (B.val.orderEmbOfFin_mem h j))⟩

/-- Unequal occupation sectors have zero vacuum pairing. -/
theorem vacuum_matrix_eq_zero_of_card_ne (R : Type*) [CommRing R] {L : ℕ} (A B : Index L)
    (h : B.val.card ≠ A.val.card) :
    matrix R L (Pi.single A 1) ⟨∅, by simp⟩ B = 0 := by
  classical
  change (dualSign B.val : R) * (colourBasis R).repr _ (colourIndex ∅ B.val) = 0
  rw [← rightProjection_coefficient, rightProjection_kernel_single_one]
  exact mul_eq_zero_of_right _ (wedge_coefficient_eq_zero_of_card_ne _ B.val _ h)


/-- The negative mode gives a sign depending on each row alone. -/
theorem det_negativeCoefficient {m : ℕ} (a b : Fin m → ℕ) :
    (Matrix.of fun i j => Lemmata.FockCircuits.negativeCoefficient (a i) (b j)).det =
      (-1 : ℤ) ^ (∑ i, a i) *
        (Matrix.of fun i j => ((a i + b j).choose (a i) : ℤ)).det := by
  simpa only [Lemmata.FockCircuits.negativeCoefficient, Nat.add_comm, Matrix.of_apply,
    Finset.prod_pow_eq_pow_sum] using
      Matrix.det_mul_column (fun i => (-1 : ℤ) ^ a i)
        (Matrix.of fun i j => ((a i + b j).choose (a i) : ℤ))

/-- With the order reversal from the vacuum contraction, the signed matrix is
exactly the integral pairing in each energy sector of Appendix B. -/
theorem signed_det_negativeCoefficient_eq_sectorPairing {n m bound : ℕ}
    (I J : EnergySector n m bound) :
    (-1 : ℤ) ^ m.choose 2 *
      (Matrix.of fun i j => Lemmata.FockCircuits.negativeCoefficient
        (Set.powersetCard.ofFinEmbEquiv.symm I.val i).val
        (Set.powersetCard.ofFinEmbEquiv.symm J.val j).val).det =
      sectorPairing n m bound I J := by
  rw [det_negativeCoefficient, ← mul_assoc, ← pow_add]
  rfl


/-- Embedding into a larger cutoff preserves the increasing enumeration of the modes. -/
theorem sectorIndex_order {n m L : ℕ} (hn : n ≤ L) (I : Set.powersetCard (Fin n) m) :
    (fun i => ((ofFinEmbEquiv.symm I i).val)) =
      (sectorIndex hn I).val.orderEmbOfFin (sectorIndex_card hn I) := by
  apply Finset.orderEmbOfFin_unique
  · intro i
    exact Finset.mem_map.mpr ⟨_, I.val.orderEmbOfFin_mem I.prop i, rfl⟩
  · exact (Fin.valOrderEmb n).strictMono.comp (ofFinEmbEquiv.symm I).strictMono

@[simp] theorem sectorIndex_energy {n m L : ℕ} (hn : n ≤ L)
    (I : Set.powersetCard (Fin n) m) : Lemmata.FockCircuits.doubledEnergy (sectorIndex hn I).val =
      doubledSectorEnergy I := by
  unfold Lemmata.FockCircuits.doubledEnergy doubledSectorEnergy
  rw [← Finset.map_orderEmbOfFin_univ (sectorIndex hn I).val (sectorIndex_card hn I),
    Finset.sum_map]
  simp only [RelEmbedding.coe_toEmbedding, ← sectorIndex_order]

private theorem vacuum_matrix_det_of_card {m L : ℕ} (I J : Index L)
    (hI : I.val.card = m) (hJ : J.val.card = m) :
    matrix ℤ L (Pi.single I 1) ⟨∅, by simp⟩ J = (-1 : ℤ) ^ m.choose 2 *
      (Matrix.of fun i j => negativeCoefficient (I.val.orderEmbOfFin hI i)
          (J.val.orderEmbOfFin hJ j)).det := by
  subst m
  rw [vacuum_matrix_det ℤ I J hJ, dualSign, hJ, Nat.choose_two_right]
  rfl

/-- The vacuum coefficient in the finite operator identity is the paper's
integral pairing, with identical orderings of the rows and columns. -/
theorem vacuum_matrix_sectorPairing {n m bound L : ℕ} (hn : n ≤ L)
    (I J : EnergySector n m bound) :
    matrix ℤ L (Pi.single (sectorIndex hn I.val) 1) ⟨∅, by simp⟩ (sectorIndex hn J.val) =
      sectorPairing n m bound I J := by
  rw [vacuum_matrix_det_of_card _ _ (sectorIndex_card hn I.val) (sectorIndex_card hn J.val),
    ← sectorIndex_order, ← sectorIndex_order]
  exact signed_det_negativeCoefficient_eq_sectorPairing I J

/-- The simultaneous matrix of vacuum entries on all nonempty states of bounded
energy is the integral block matrix from Appendix B. -/
theorem vacuum_matrix_crossingPairing {n bound L : ℕ} (hn : n ≤ L)
    (I J : Σ m : Fin n, EnergySector n (m.val + 1) bound) :
    matrix ℤ L (Pi.single (sectorIndex hn I.2.val) 1) ⟨∅, by simp⟩ (sectorIndex hn J.2.val) =
      crossingPairing n bound I J := by
  obtain ⟨i, I⟩ := I
  obtain ⟨j, J⟩ := J
  by_cases h : i = j
  · subst j
    rw [crossingPairing, Matrix.blockDiagonal'_apply_eq]
    exact vacuum_matrix_sectorPairing hn I J
  · rw [crossingPairing, Matrix.blockDiagonal'_apply_ne
      (fun k : Fin n => sectorPairing n (k.val + 1) bound) I J h]
    apply vacuum_matrix_eq_zero_of_card_ne
    simp only [sectorIndex_card]
    exact fun hij => h (Fin.ext (by omega))

end Crossing

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ShiftedBlocks
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Assembly of the shifted crossing blocks

Appendix B indexes a block by the particle number and the two doubled source
energies. We extend both factors of each cut by zero at incompatible source
indices, concatenate their intermediate coordinates, and remove the integral
pairing by its inverse. Each cut retains its own set of intermediate states.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

open scoped BigOperators

theorem blockCoordinates_card_le (n H : ℕ) (M : Type*) [Fintype M] :
    Fintype.card (BlockCoordinates n H M) ≤ n * (H + 1)^3 * Fintype.card M := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : CrossingBlock n H, (H + 1) * Fintype.card M := by
      apply Finset.sum_le_sum
      intro t _
      rw [Fintype.card_prod, Fintype.card_fin]
      apply Nat.mul_le_mul_right
      have := t.2.1.isLt
      have := t.2.2.isLt
      unfold blockPoleDegree
      omega
    _ = _ := by simp [CrossingBlock] <;> ring

/-- Concatenate the local factorizations and apply the inverse of the signed
integral pairing. The first summand factors on `(i, α) | (j, β)` and the second
on `(i, β) | (j, α)`. -/
theorem assembleCrossingBlocks (n H : ℕ) (Y K L : Type*)
    [Fintype K] [Fintype L] [DecidableEq Y]
    (blocks : ∀ t : CrossingBlock n H, BlockDecomposition t Y K L) :
    ∃ (a b : BlockCoordinates n H K → CrossingState n H → Y → ℤ)
      (c d : BlockCoordinates n H L → CrossingState n H → Y → ℤ),
      ∀ i j α β, ∑ k, a k i α * b k j β + ∑ l, c l i β * d l j α =
        (if i = j then 1 else 0) * (if α = β then 1 else 0) := by
  classical
  unfold BlockDecomposition at blocks
  choose a b c d hblock using blocks
  let a' (v : BlockCoordinates n H K) := extendByZero (a v.1 v.2)
  let b' (v : BlockCoordinates n H K) := extendByZero (b v.1 v.2)
  let c' (v : BlockCoordinates n H L) := extendByZero (c v.1 v.2)
  let d' (v : BlockCoordinates n H L) := extendByZero (d v.1 v.2)
  suffices h : ∀ i j α β, ∑ k, a' k i α * b' k j β + ∑ l, c' l i β * d' l j α =
      crossingPairing n H i j * (if α = β then 1 else 0) by
    obtain ⟨a'', c'', h'⟩ :=
      normalizeCrossing a' b' c' d' _ (crossingPairing_isUnit n H) h
    exact ⟨a'', b', c'', d', h'⟩
  intro i j α β
  rw [Fintype.sum_sigma, Fintype.sum_sigma, ← Finset.sum_add_distrib]
  let t₀ : CrossingBlock n H := (i.1, sourceGrade i, sourceGrade j)
  have off (t : CrossingBlock n H) (h : t ≠ t₀ ∨ i.1 ≠ j.1) :
      ¬(isBlockRow t i ∧ isBlockColumn t j) := by
    rintro ⟨hr, hc⟩
    obtain ⟨hm, he⟩ := Prod.mk.inj hr
    obtain ⟨hm', he'⟩ := Prod.mk.inj hc
    have ht : t = t₀ := Prod.ext hm (Prod.ext he he')
    exact h.elim (· ht) (· (hm.symm.trans hm'))
  have zero (t : CrossingBlock n H) (ht : ¬(isBlockRow t i ∧ isBlockColumn t j)) :
      ∑ k, a' ⟨t, k⟩ i α * b' ⟨t, k⟩ j β +
        ∑ l, c' ⟨t, l⟩ i β * d' ⟨t, l⟩ j α = 0 := by
    by_cases hr : isBlockRow t i
    · have hc : ¬isBlockColumn t j := fun hc => ht ⟨hr, hc⟩
      simp [b', d', extendByZero, hc]
    · simp [a', c', extendByZero, hr]
  by_cases hij : i.1 = j.1
  · rw [Finset.sum_eq_single t₀]
    · have hr : isBlockRow t₀ i := rfl
      have hc : isBlockColumn t₀ j := Prod.ext hij rfl
      simpa only [a', b', c', d', extendByZero, dite_eq_left hr, dite_eq_left hc] using
        hblock t₀ ⟨i, hr⟩ ⟨j, hc⟩ α β
    · intro t _ ht
      exact zero t (off t (.inl ht))
    · simp
  · rw [Finset.sum_eq_zero (fun t _ => zero t (off t (.inr hij)))]
    rcases i with ⟨mi, i⟩
    rcases j with ⟨mj, j⟩
    rw [crossingPairing, Matrix.blockDiagonal'_apply_ne _ _ _ hij, zero_mul]


open Lemmata.FockCircuits.FiniteIdentity

private theorem degree_of_inhabited_block {n H : ℕ} {t : CrossingBlock n H}
    (i : BlockRows t) (j : BlockColumns t) :
    2 * blockPoleDegree t + 2 = t.2.1.val + t.2.2.val := by
  have hi := Prod.mk.inj i.property
  have hj := Prod.mk.inj j.property
  have he : t.2.1.val = doubledSectorEnergy i.val.2.val := congrArg Fin.val hi.2
  have he' : t.2.2.val = doubledSectorEnergy j.val.2.val := congrArg Fin.val hj.2
  have hm := congrArg Fin.val (hi.1.symm.trans hj.1)
  rw [blockPoleDegree, he, he', doubledSectorEnergy_eq, doubledSectorEnergy_eq]
  omega

/-- Integral crossing at a fixed energy cutoff and shift. The finite-mode
window contains the coefficient of both products, and the sizes of the two
intermediate spaces retain the signs of the shift. -/
theorem finiteShiftedCrossing (N B H E : ℕ) (s : ℤ)
    (hHN : H ≤ N) (hcut : E + B + H + 4 ≤ 2 * N)
    (hs : |2 * (-s - 1)| ≤ (B : ℤ)) :
    ∃ (a b : BlockCoordinates H H (CrossingCutoff N ((E : ℤ) + H + 2*s)) →
        CrossingState H H → CrossingCutoff N E → ℤ)
      (c d : BlockCoordinates H H (CrossingCutoff N ((E : ℤ) + H - 2*s)) →
        CrossingState H H → CrossingCutoff N E → ℤ),
      ∀ i j α β, ∑ k, a k i α * b k j β + ∑ l, c l i β * d l j α =
        (if i = j then 1 else 0) * (if α = β then 1 else 0) := by
  apply assembleCrossingBlocks
  intro t
  classical
  by_cases ht : Nonempty (BlockRows t × BlockColumns t)
  · obtain ⟨⟨i₀, j₀⟩⟩ := ht
    let A (i : BlockRows t) := sectorIndex hHN i.val.2.val
    let C (j : BlockColumns t) := sectorIndex hHN j.val.2.val
    have hA (i : BlockRows t) : Lemmata.FockCircuits.doubledEnergy (A i).val = t.2.1.val := by
      simp only [A, sectorIndex_energy]
      exact congrArg Fin.val (Prod.mk.inj i.property).2.symm
    have hC (j : BlockColumns t) : Lemmata.FockCircuits.doubledEnergy (C j).val = t.2.2.val := by
      simp only [C, sectorIndex_energy]
      exact congrArg Fin.val (Prod.mk.inj j.property).2.symm
    have hcA (i : BlockRows t) : (A i).val.card = t.1.val + 1 := by
      simp only [A, sectorIndex_card, (Prod.mk.inj i.property).1]
    have hcC (j : BlockColumns t) : (C j).val.card = t.1.val + 1 := by
      simp only [C, sectorIndex_card, (Prod.mk.inj j.property).1]
    obtain ⟨p, q, r, u, hf⟩ := fock_block_cuts N B H E t.2.1.val t.2.2.val
      (t.1.val + 1) (blockPoleDegree t) s A C hA hC hcA hcC
      (degree_of_inhabited_block i₀ j₀) (Nat.le_of_lt_succ t.2.1.isLt)
      (Nat.le_of_lt_succ t.2.2.isLt) hcut hs
    refine ⟨p, q, r, u, ?_⟩
    intro i j α β
    simpa only [A, C, vacuum_matrix_crossingPairing] using (hf i j α β).symm
  · exact ⟨0, 0, 0, 0, fun i j => (ht ⟨(i, j)⟩).elim⟩

end Crossing

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ShiftedCrossing
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Integral factorizations for the two-wire crossing tensor

The wire labels are numbered from zero, and each of the two summands has its
own number of factor coordinates. The four integer arrays can be reduced into
any field without changing either cut.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

open Filter
open scoped BigOperators Topology

private theorem padded_contraction {K X Y : Type*} [Fintype K] {r : ℕ}
    (hr : Fintype.card K ≤ r) (f g : K → X → Y → ℤ) (i j : X) (α β : Y) :
    ∑ k, padded r f k i α * padded r g k j β = ∑ k, f k i α * g k j β := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [Fin.sum_trunc (hf := fun k => by simp [padded, Fin.natAdd])]
  simpa [padded] using (Fintype.equivFin K).symm.sum_comp (fun k => f k i α * g k j β)

/-- Convert the state and factor indices of an integral crossing to numbered
wires, padding each cut independently to its prescribed bound. -/
theorem integralCrossing_of_factors {X Y K L : Type*}
    [Fintype X] [Fintype Y] [Fintype K] [Fintype L] [DecidableEq X] [DecidableEq Y]
    {x y plus minus : ℕ} (hx : Fintype.card X = x) (hy : Fintype.card Y = y)
    (hk : Fintype.card K ≤ plus) (hl : Fintype.card L ≤ minus)
    (a b : K → X → Y → ℤ) (c d : L → X → Y → ℤ)
    (h : ∀ i j α β, ∑ k, a k i α * b k j β + ∑ k, c k i β * d k j α =
      (if i = j then 1 else 0) * (if α = β then 1 else 0)) :
    Nonempty (IntegralCrossing x y plus minus) := by
  let ex := (Fintype.equivFinOfCardEq hx).symm
  let ey := (Fintype.equivFinOfCardEq hy).symm
  refine ⟨⟨fun k i α => padded _ a k (ex i) (ey α),
    fun k j β => padded _ b k (ex j) (ey β), fun k i β => padded _ c k (ex i) (ey β),
    fun k j α => padded _ d k (ex j) (ey α), ?_⟩⟩
  intro i j α β
  rw [padded_contraction hk, padded_contraction hl, h]
  simp


/-- Finite, integer form of the shifted crossing in doubled energy units.
The first wire omits the empty state, and the intermediate cutoffs differ by
twice the Laurent coefficient shift. -/
theorem integral_shifted_crossing_oai (H E : ℕ) (s : ℤ) :
    Nonempty (IntegralCrossing (cutoffCount H - 1) (cutoffCount E)
      ((H+1)^4 * cutoffCount ((E : ℤ) + H + 2*s).toNat)
      ((H+1)^4 * cutoffCount ((E : ℤ) + H - 2*s).toNat)) := by
  let B := (2*(-s-1)).natAbs
  let N := E + B + H + 4
  have hs : |2*(-s-1)| ≤ (B : ℤ) := by simp [B]
  obtain ⟨a, b, c, d, hid⟩ := finiteShiftedCrossing N B H E s (by dsimp [N]; omega)
    (by dsimp [N]; omega) hs
  have bound (v : ℤ) : Fintype.card (BlockCoordinates H H (CrossingCutoff N v)) ≤
      (H+1)^4 * cutoffCount v.toNat := by
    apply (blockCoordinates_card_le H H (CrossingCutoff N v)).trans
    apply Nat.mul_le_mul _ (modeCutoff_card_le N v)
    calc
      H * (H+1)^3 ≤ (H+1) * (H+1)^3 := Nat.mul_le_mul_right _ (by omega)
      _ = (H+1)^4 := by ring
  exact integralCrossing_of_factors (crossingState_card H) (modeCutoff_card_eq N E (by dsimp [N]; omega))
    (bound _) (bound _) a b c d hid

end Crossing

end VPVNP
end Computability
end OAI
end

theorem solution : type_of% @OAI.Computability.VPVNP.Crossing.integral_shifted_crossing_oai := @OAI.Computability.VPVNP.Crossing.integral_shifted_crossing_oai
