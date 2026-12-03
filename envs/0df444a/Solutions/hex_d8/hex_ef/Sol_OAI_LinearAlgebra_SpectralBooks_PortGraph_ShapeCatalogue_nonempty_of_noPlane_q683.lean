-- Prove2me | solution 1 for OAI.LinearAlgebra.SpectralBooks.PortGraph.ShapeCatalogue.nonempty_of_noPlane_q683
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T21:11:50.414535+00:00
-- url     : https://prove2.me/submissions/0a781f7d-6535-4fce-870f-bdc6512e0c98

import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.EuclideanDomain.Field
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Cone.Dual
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Strong
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Seminorm
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.FinEnum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Piecewise
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Star
import Mathlib.Data.List.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Lex
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.Range
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Star
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sigma.Order
import Mathlib.Data.Sym.Card
import Mathlib.Dynamics.FixedPoints.Basic
import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.EckmannHilton
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.GroupAction.Ring
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Support
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.LinearAlgebra.AffineSpace.Slope
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Logic.Equiv.Sum
import Mathlib.Logic.Relation
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Lattice.Nat
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Linarith.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.SplitIfs
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.SeparationQuotient.Basic
import Mathlib.Topology.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.Homotopy.HSpaces
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Homotopy.LocallyContractible
import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.Homotopy.Product
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Subpath
import Mathlib.Topology.UnitInterval
import Definitions.hex_3b.hex_58.Def_OAIQ556S000
import Definitions.hex_54.hex_13.Def_OAIQ683EF002
import Theorems.hex_74.hex_48.Thm_OAI_LinearAlgebra_SpectralBooks_exists_jointly_convex_spectral_plane_q683

section
-- module Solutions.OAIQ683EF.MatrixMultiplication_AuxiliarySeparation_Convex_ConeSupport
attribute [-instance] _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.deckAction _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Independent generators for a finite conical combination

Every conical combination can be expressed using a linearly independent
subfamily of its original generators.
-/

namespace MatrixMultiplication.AuxiliarySeparation

variable {I E : Type*} [AddCommGroup E] [Module ℝ E]

private theorem exists_positive_relation (A : I → E) (s : Finset I)
    (h : ¬ LinearIndependent ℝ (fun i : s ↦ A i)) :
    ∃ g : I → ℝ, (∑ i ∈ s, g i • A i) = 0 ∧ ∃ i ∈ s, 0 < g i := by
  classical
  obtain ⟨g, hg, i, hi, hgi⟩ :=
    (not_linearIndepOn_finset_iff (R := ℝ) (v := A)).mp h
  rcases lt_or_gt_of_ne hgi with hneg | hpos
  · refine ⟨fun j ↦ -g j, ?_, i, hi, neg_pos.mpr hneg⟩
    simp_rw [neg_smul, Finset.sum_neg_distrib, hg, neg_zero]
  · exact ⟨g, hg, i, hi, hpos⟩

private theorem exists_nonneg_representation_erase [DecidableEq I] (A : I → E) (s : Finset I)
    (w : I → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (h : ¬ LinearIndependent ℝ (fun i : s ↦ A i)) :
    ∃ i ∈ s, ∃ v : I → ℝ, (∀ j ∈ s.erase i, 0 ≤ v j) ∧
      (∑ j ∈ s.erase i, v j • A j) = ∑ j ∈ s, w j • A j := by
  classical
  obtain ⟨g, hg, i, hi, hgi⟩ := exists_positive_relation A s h
  let p := s.filter fun i ↦ 0 < g i
  obtain ⟨i₀, hi₀, hmin⟩ :
      ∃ i₀ ∈ p, ∀ j ∈ p, w i₀ / g i₀ ≤ w j / g j := by
    apply p.exists_min_image
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, hgi⟩⟩
  have hi₀s : i₀ ∈ s := (Finset.mem_filter.mp hi₀).1
  have hgi₀ : 0 < g i₀ := (Finset.mem_filter.mp hi₀).2
  let v : I → ℝ := fun j ↦ w j - w i₀ / g i₀ * g j
  have hvi₀ : v i₀ = 0 := by simp [v, ne_of_gt hgi₀]
  refine ⟨i₀, hi₀s, v, ?_, ?_⟩
  · intro j hj
    have hjs : j ∈ s := Finset.mem_of_mem_erase hj
    dsimp [v]
    apply sub_nonneg.mpr
    by_cases hjp : j ∈ p
    · have hgj : 0 < g j := (Finset.mem_filter.mp hjp).2
      exact (le_div_iff₀ hgj).mp (hmin j hjp)
    · have hgj : g j ≤ 0 := by
        simpa only [p, Finset.mem_filter, hjs, true_and, not_lt] using hjp
      exact (mul_nonpos_of_nonneg_of_nonpos
        (div_nonneg (hw i₀ hi₀s) hgi₀.le) hgj).trans (hw j hjs)
  · calc
      (∑ j ∈ s.erase i₀, v j • A j) = ∑ j ∈ s, v j • A j := by
        apply Finset.sum_erase
        rw [hvi₀, zero_smul]
      _ = ∑ j ∈ s, w j • A j := by
        simp only [v, sub_smul, mul_smul, Finset.sum_sub_distrib,
          ← Finset.smul_sum, hg, smul_zero, sub_zero]

/-- A nonnegative finite combination uses a linearly independent subfamily
after possibly changing its coefficients. -/
theorem exists_nonneg_representation_linearIndependent (A : I → E) (s : Finset I)
    (w : I → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    ∃ t : Finset I, t ⊆ s ∧ LinearIndependent ℝ (fun i : t ↦ A i) ∧
      ∃ v : I → ℝ, (∀ i ∈ t, 0 ≤ v i) ∧
        (∑ i ∈ t, v i • A i) = ∑ i ∈ s, w i • A i := by
  classical
  induction s using Finset.strongInductionOn generalizing w with
  | _ s ih =>
    by_cases hs : LinearIndependent ℝ (fun i : s ↦ A i)
    · exact ⟨s, Finset.Subset.refl _, hs, w, hw, rfl⟩
    · obtain ⟨i, hi, v, hv, heq⟩ := exists_nonneg_representation_erase A s w hw hs
      obtain ⟨t, hts, ht, z, hz, hzeq⟩ := ih (s.erase i) (Finset.erase_ssubset hi) v hv
      exact ⟨t, hts.trans (Finset.erase_subset _ _), ht, z, hz, hzeq.trans heq⟩

/-- Every element of a finitely generated cone belongs to the cone generated
by some linearly independent subfamily of the given generators. -/
theorem exists_linearIndependent_subcone [Fintype I] (A : I → E) {x : E}
    (hx : x ∈ PointedCone.hull ℝ (Set.range A)) :
    ∃ s : Finset I, LinearIndependent ℝ (fun i : s ↦ A i) ∧
      x ∈ PointedCone.hull ℝ (Set.range (fun i : s ↦ A i)) := by
  classical
  obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun {c : ℝ // 0 ≤ c}).mp hx
  obtain ⟨s, _, hs, v, hv, heq⟩ :=
    exists_nonneg_representation_linearIndependent A Finset.univ
      (fun i ↦ (w i : ℝ)) (fun i _ ↦ (w i).property)
  refine ⟨s, hs, ?_⟩
  have hsum : (∑ i ∈ s, v i • A i) = x := by
    exact heq.trans (by simpa only [← Nonneg.coe_smul] using hw)
  rw [← hsum]
  apply Submodule.sum_mem
  intro i hi
  exact PointedCone.smul_mem _ (hv i hi)
    (PointedCone.subset_hull ⟨⟨i, hi⟩, rfl⟩)

end MatrixMultiplication.AuxiliarySeparation

end OAI
end

section
-- module Solutions.OAIQ683EF.MatrixMultiplication_AuxiliarySeparation_Convex_FiniteConeClosed
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.deckAction _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.totalSpace_t2 _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Closed finitely generated cones
-/

open Topology

namespace MatrixMultiplication.AuxiliarySeparation

/-- A finite conic combination is a sum with nonnegative coefficients. -/
theorem mem_pointedCone_hull_range_iff {I E : Type*} [Fintype I]
    [AddCommGroup E] [Module ℝ E] (A : I → E) (x : E) :
    x ∈ PointedCone.hull ℝ (Set.range A) ↔
      ∃ c : I → ℝ, (∀ i, 0 ≤ c i) ∧ ∑ i, c i • A i = x := by
  rw [PointedCone.hull, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨fun i ↦ (c i : ℝ), fun i ↦ (c i).2, hc⟩
  · rintro ⟨c, hc, hcx⟩
    exact ⟨fun i ↦ ⟨c i, hc i⟩, hcx⟩

/-- The cone spanned by a finite linearly independent family is closed. -/
theorem isClosed_pointedCone_hull_range_of_linearIndependent
    {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : I → E) (hA : LinearIndependent ℝ A) :
    IsClosed (PointedCone.hull ℝ (Set.range A) : Set E) := by
  let f := Fintype.linearCombination ℝ A
  have hf : IsClosedEmbedding f :=
    LinearMap.isClosedEmbedding_of_injective
      (LinearMap.ker_eq_bot.mpr hA.fintypeLinearCombination_injective)
  have hnonneg : IsClosed {c : I → ℝ | ∀ i, 0 ≤ c i} := by
    simpa only [Set.ofPred_forall] using
      isClosed_iInter fun i ↦ isClosed_le (continuous_const : Continuous fun _ : I → ℝ ↦ (0 : ℝ)) (continuous_apply i)
  have heq : (PointedCone.hull ℝ (Set.range A) : Set E) =
      f '' {c : I → ℝ | ∀ i, 0 ≤ c i} := by
    ext x
    change x ∈ PointedCone.hull ℝ (Set.range A) ↔ _
    rw [mem_pointedCone_hull_range_iff]
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    rfl
  rw [heq]
  exact hf.isClosedMap _ hnonneg

/-- A cone generated by a finite family of real vectors is closed. -/
theorem isClosed_pointedCone_hull_range
    {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : I → E) :
    IsClosed (PointedCone.hull ℝ (Set.range A) : Set E) := by
  classical
  let S := {s : Finset I // LinearIndependent ℝ (fun i : s ↦ A i)}
  have heq : (PointedCone.hull ℝ (Set.range A) : Set E) =
      ⋃ s : S, (PointedCone.hull ℝ (Set.range (fun i : s.1 ↦ A i)) : Set E) := by
    ext x
    constructor
    · intro hx
      obtain ⟨s, hs, hx⟩ := exists_linearIndependent_subcone A hx
      exact Set.mem_iUnion.mpr ⟨⟨s, hs⟩, hx⟩
    · intro hx
      obtain ⟨s, hs⟩ := Set.mem_iUnion.mp hx
      apply Submodule.span_mono _ hs
      rintro _ ⟨i, rfl⟩
      exact ⟨i.1, rfl⟩
  rw [heq]
  exact isClosed_iUnion_of_finite fun s : S ↦
    isClosed_pointedCone_hull_range_of_linearIndependent _ s.2

end MatrixMultiplication.AuxiliarySeparation

end OAI
end

section
-- module Solutions.OAIQ683EF.MatrixMultiplication_AuxiliarySeparation_Convex_RationalDenominators
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Clearing denominators in nonnegative rational families
-/

namespace MatrixMultiplication.AuxiliarySeparation

/-- Every natural multiple of a denominator clears its nonnegative rational. -/
theorem exists_nat_eq_mul_rat_of_den_dvd {q : ℚ} (hq : 0 ≤ q)
    {D : ℕ} (hD : q.den ∣ D) :
    ∃ c : ℕ, (D : ℚ) * q = (c : ℚ) := by
  obtain ⟨k, rfl⟩ := hD
  refine ⟨k * q.num.toNat, ?_⟩
  have hnum : (q.num.toNat : ℚ) = (q.num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)
  push_cast
  rw [hnum]
  calc
    (q.den : ℚ) * k * q = k * ((q.den : ℚ) * q) := by ring
    _ = k * (q.num : ℚ) := by rw [Rat.den_mul_eq_num]

/-- A finite nonnegative rational family has a common positive denominator
which turns every coefficient into a natural number. -/
theorem exists_nat_mul_eq_nat {I : Type*} [Fintype I]
    (q : I → ℚ) (hq : ∀ i, 0 ≤ q i) :
    ∃ D : ℕ, 0 < D ∧ ∃ c : I → ℕ, ∀ i, (D : ℚ) * q i = (c i : ℚ) := by
  classical
  let D : ℕ := ∏ i, (q i).den
  have hD : 0 < D := Finset.prod_pos fun i _ ↦ (q i).den_pos
  have hc : ∀ i, ∃ c : ℕ, (D : ℚ) * q i = (c : ℚ) := by
    intro i
    exact exists_nat_eq_mul_rat_of_den_dvd (hq i)
      (Finset.dvd_prod_of_mem (fun j ↦ (q j).den) (Finset.mem_univ i))
  choose c hc using hc
  exact ⟨D, hD, c, hc⟩

end MatrixMultiplication.AuxiliarySeparation

end OAI
end

section
-- module Solutions.OAIQ683EF.MatrixMultiplication_AuxiliarySeparation_Convex_RationalSpan
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Descent of rational linear systems

A rational linear system which has a real solution also has a rational solution.
The proof applies a rational-linear projection from the reals onto the rationals.
-/

namespace MatrixMultiplication.AuxiliarySeparation

/-- A rational-linear functional on the reals taking `1` to `1`. -/
theorem exists_ratLinear_one :
    ∃ p : ℝ →ₗ[ℚ] ℚ, p 1 = 1 :=
  Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1 : ℝ) ≠ 0)

/-- A rational-linear projection from the reals to the rationals. -/
theorem exists_ratLinear_retraction :
    ∃ p : ℝ →ₗ[ℚ] ℚ, ∀ q : ℚ, p (q : ℝ) = q := by
  obtain ⟨p, hp⟩ := exists_ratLinear_one
  refine ⟨p, fun q ↦ ?_⟩
  have h := p.map_smul q (1 : ℝ)
  simpa [hp] using h

end MatrixMultiplication.AuxiliarySeparation

end OAI
end

section
-- module Solutions.OAIQ683EF.MatrixMultiplication_AuxiliarySeparation_Convex_RationalCone
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!+# Rational nonnegative certificates

Finite rational linear systems with a nonnegative real solution have a
nonnegative rational solution. Affinely independent convex representations
allow a rational-linear projection to preserve the coefficients exactly.
-/

namespace MatrixMultiplication.AuxiliarySeparation

/-- In an affinely independent rational family, the coefficients of a real
convex representation of a rational point are rational. -/
theorem exists_rat_convex_weights_of_affineIndependent
    {I J : Type*} [Fintype I] (v : I → J → ℚ) (b : J → ℚ)
    (w : I → ℝ)
    (hpos : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (heq : ∑ i, w i • rationalVectorCast (v i) = rationalVectorCast b)
    (hind : AffineIndependent ℝ (fun i ↦ rationalVectorCast (v i))) :
    ∃ q : I → ℚ, (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 ∧
      ∑ i, q i • v i = b := by
  classical
  obtain ⟨p, hp⟩ := exists_ratLinear_retraction
  have hpone : p 1 = 1 := by simpa using hp 1
  let q : I → ℚ := fun i ↦ p (w i)
  have hqsum : ∑ i, q i = 1 := by
    simpa only [q, map_sum, hpone] using congrArg p hsum
  have hqeq : ∑ i, q i • v i = b := by
    funext j
    have hj := congrFun heq j
    simp only [Finset.sum_apply, Pi.smul_apply, rationalVectorCast_apply,
      smul_eq_mul] at hj
    have hj' := congrArg p hj
    simp only [map_sum, hp] at hj'
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    convert hj' using 1
    all_goals try with_reducible_and_instances rfl
    apply Finset.sum_congr rfl
    intro i _
    have hm := p.map_smul (v i j) (w i)
    simpa only [q, Rat.smul_def, smul_eq_mul, mul_comm] using hm.symm
  have hqsumReal : ∑ i, (q i : ℝ) = 1 := by exact_mod_cast hqsum
  have hqeqReal :
      ∑ i, (q i : ℝ) • rationalVectorCast (v i) = rationalVectorCast b := by
    funext j
    have hj := congrFun hqeq j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj
    simpa only [Finset.sum_apply, Pi.smul_apply, rationalVectorCast_apply,
      smul_eq_mul] using (show (∑ i, (q i : ℝ) * (v i j : ℝ)) = (b j : ℝ) by
        exact_mod_cast hj)
  have hqw : ∀ i, (q i : ℝ) = w i := by
    intro i
    exact hind.eq_of_sum_eq_sum (s := Finset.univ)
      (hqsumReal.trans hsum.symm) (hqeqReal.trans heq.symm) i (Finset.mem_univ i)
  refine ⟨q, ?_, hqsum, hqeq⟩
  intro i
  exact_mod_cast (hqw i ▸ hpos i : 0 ≤ (q i : ℝ))

/-- Taking the convex hull of rational vectors in real space does not create
new rational points. -/
theorem rationalVectorCast_mem_convexHull_descend
    {J : Type*} {s : Set (J → ℚ)} {b : J → ℚ}
    (h : rationalVectorCast b ∈ convexHull ℝ (rationalVectorCast '' s)) :
    b ∈ convexHull ℚ s := by
  classical
  obtain ⟨I, hI, z, w, hz, hind, hpos, hsum, heq⟩ :=
    eq_pos_convex_span_of_mem_convexHull h
  let : Fintype I := hI
  have hv : ∀ i, ∃ v ∈ s, rationalVectorCast v = z i := by
    intro i
    exact hz (Set.mem_range_self i)
  choose v hv hvc using hv
  obtain ⟨q, hqpos, hqsum, hqeq⟩ :=
    exists_rat_convex_weights_of_affineIndependent v b w (fun i ↦ (hpos i).le)
      hsum (by simpa only [hvc] using heq) (by simpa only [hvc] using hind)
  exact mem_convexHull_of_exists_fintype q v hqpos hqsum hv hqeq

/-- A rational point in the real cone generated by a finite rational family
already lies in the rational cone generated by that family. -/
theorem mem_rationalCone_of_nonneg_real_solution
    {I J : Type*} [Fintype I] (A : I → J → ℚ) (b : J → ℚ)
    (x : I → ℝ) (hxpos : ∀ i, 0 ≤ x i)
    (hxeq : ∀ j, ∑ i, x i * (A i j : ℝ) = (b j : ℝ)) :
    b ∈ PointedCone.hull ℚ (Set.range A) := by
  classical
  obtain ⟨N, hN⟩ := exists_nat_gt (∑ i, x i)
  have hNpos : (0 : ℝ) < N :=
    (Finset.sum_nonneg fun i _ ↦ hxpos i).trans_lt hN
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hNrat : (N : ℚ) ≠ 0 := by exact_mod_cast hNne
  let scaled : J → ℚ := fun j ↦ b j / N
  let v : Option I → J → ℚ := fun i ↦ match i with
    | none => 0
    | some i => A i
  let w : Option I → ℝ := fun i ↦ match i with
    | none => 1 - (∑ i, x i) / N
    | some i => x i / N
  have hwpos : ∀ i, 0 ≤ w i := by
    intro i
    cases i with
    | none =>
      change 0 ≤ 1 - (∑ i, x i) / N
      exact sub_nonneg.mpr ((div_le_one hNpos).2 hN.le)
    | some i => exact div_nonneg (hxpos i) hNpos.le
  have hwsum : ∑ i, w i = 1 := by
    simp only [Fintype.sum_option, w, ← Finset.sum_div]
    ring
  have hweq : ∑ i, w i • rationalVectorCast (v i) = rationalVectorCast scaled := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Fintype.sum_option, w, v, rationalVectorCast_apply, Pi.zero_apply,
      Rat.cast_zero, mul_zero, zero_add, scaled, Rat.cast_div, Rat.cast_natCast]
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div, hxeq]
  let s : Set (J → ℚ) := insert 0 (Set.range A)
  have hv : ∀ i, rationalVectorCast (v i) ∈ rationalVectorCast '' s := by
    intro i
    refine ⟨v i, ?_, rfl⟩
    cases i with
    | none => exact Set.mem_insert 0 _
    | some i => exact Set.mem_insert_of_mem 0 (Set.mem_range_self i)
  have hcReal : rationalVectorCast scaled ∈
      convexHull ℝ (rationalVectorCast '' s) :=
    mem_convexHull_of_exists_fintype w (fun i ↦ rationalVectorCast (v i))
      hwpos hwsum hv hweq
  have hcRat : scaled ∈ convexHull ℚ s :=
    rationalVectorCast_mem_convexHull_descend hcReal
  have hs : s ⊆ PointedCone.hull ℚ (Set.range A) := by
    intro a ha
    rcases ha with rfl | ha
    · exact Submodule.zero_mem _
    · exact PointedCone.subset_hull ha
  have hscaled : scaled ∈ PointedCone.hull ℚ (Set.range A) :=
    convexHull_min hs (PointedCone.convex _) hcRat
  have hscale : (N : ℚ) • scaled = b := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, scaled]
    field_simp
  rw [← hscale]
  exact PointedCone.smul_mem _ (Nat.cast_nonneg N) hscaled

/-- Nonnegative solvability of a finite rational linear system descends from
real coefficients to rational coefficients. The equation index type may be
infinite. -/
theorem exists_nonneg_rat_solution_of_real
    {I J : Type*} [Fintype I] (A : I → J → ℚ) (b : J → ℚ)
    (h : ∃ x : I → ℝ, (∀ i, 0 ≤ x i) ∧
      ∀ j, ∑ i, x i * (A i j : ℝ) = (b j : ℝ)) :
    ∃ q : I → ℚ, (∀ i, 0 ≤ q i) ∧ ∀ j, ∑ i, q i * A i j = b j := by
  obtain ⟨x, hxpos, hxeq⟩ := h
  have hb := mem_rationalCone_of_nonneg_real_solution A b x hxpos hxeq
  obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun {c : ℚ // 0 ≤ c}).1 hb
  refine ⟨fun i ↦ (q i : ℚ), fun i ↦ (q i).property, ?_⟩
  intro j
  have hj := congrFun hq j
  simpa only [Finset.sum_apply, Pi.smul_apply, ← Nonneg.coe_smul, smul_eq_mul] using hj

/-- Clearing denominators turns a nonnegative real solution of a rational
system into a positive integer multiple with natural coefficients. -/
theorem exists_nat_scaled_solution_of_nonneg_real
    {I J : Type*} [Fintype I] (A : I → J → ℚ) (b : J → ℚ)
    (h : ∃ x : I → ℝ, (∀ i, 0 ≤ x i) ∧
      ∀ j, ∑ i, x i * (A i j : ℝ) = (b j : ℝ)) :
    ∃ D : ℕ, 0 < D ∧ ∃ c : I → ℕ,
      ∀ j, ∑ i, (c i : ℚ) * A i j = (D : ℚ) * b j := by
  obtain ⟨q, hqpos, hqeq⟩ := exists_nonneg_rat_solution_of_real A b h
  obtain ⟨D, hDpos, c, hc⟩ := exists_nat_mul_eq_nat q hqpos
  refine ⟨D, hDpos, c, fun j ↦ ?_⟩
  calc
    ∑ i, (c i : ℚ) * A i j = ∑ i, ((D : ℚ) * q i) * A i j := by simp only [hc]
    _ = (D : ℚ) * ∑ i, q i * A i j := by rw [Finset.mul_sum]; simp only [mul_assoc]
    _ = (D : ℚ) * b j := by rw [hqeq]

/-- Integer form of finite cone certificate extraction. This is the form used
when the selected additive relations have integral coefficients. -/
theorem exists_nat_scaled_int_solution_of_nonneg_real
    {I J : Type*} [Fintype I] (A : I → J → ℤ) (b : J → ℤ)
    (h : ∃ x : I → ℝ, (∀ i, 0 ≤ x i) ∧
      ∀ j, ∑ i, x i * (A i j : ℝ) = (b j : ℝ)) :
    ∃ D : ℕ, 0 < D ∧ ∃ c : I → ℕ,
      ∀ j, ∑ i, (c i : ℤ) * A i j = (D : ℤ) * b j := by
  obtain ⟨x, hxpos, hxeq⟩ := h
  obtain ⟨D, hDpos, c, hc⟩ :=
    exists_nat_scaled_solution_of_nonneg_real
      (fun i j ↦ (A i j : ℚ)) (fun j ↦ (b j : ℚ))
      ⟨x, hxpos, by simpa using hxeq⟩
  refine ⟨D, hDpos, c, fun j ↦ ?_⟩
  exact_mod_cast hc j

end MatrixMultiplication.AuxiliarySeparation

end OAI
end

section
-- module Solutions.OAIQ683EF.MatrixMultiplication_AuxiliarySeparation_Convex_Farkas
attribute [-instance] _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.deckAction _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Finite rational cone duality

A finite family of integral vectors admits a normalized nonnegative linear
functional whenever the negative normalizing vector has no positive integral
multiple in the monoid generated by the family.
-/

namespace MatrixMultiplication.AuxiliarySeparation

/-- Closed-cone separation followed by rational certificate extraction yields
a normalized nonnegative linear functional. -/
theorem exists_normalized_nonneg_linear_of_no_nat_certificate_of_isClosed
    {I J : Type*} [Fintype I] [Fintype J]
    (A : I → J → ℤ) (u : J → ℤ)
    (hclosed : IsClosed (PointedCone.hull ℝ
      (Set.range (fun i j ↦ (A i j : ℝ))) : Set (J → ℝ)))
    (hno : ¬ ∃ D : ℕ, 0 < D ∧ ∃ c : I → ℕ,
      ∀ j, ∑ i, (c i : ℤ) * A i j = -(D : ℤ) * u j) :
    ∃ L : (J → ℝ) →ₗ[ℝ] ℝ,
      L (fun j ↦ (u j : ℝ)) = 1 ∧
      ∀ i, 0 ≤ L (fun j ↦ (A i j : ℝ)) := by
  classical
  let C : ProperCone ℝ (J → ℝ) :=
    { toSubmodule := PointedCone.hull ℝ (Set.range (fun i j ↦ (A i j : ℝ)))
      isClosed' := hclosed }
  have houtside : -(fun j ↦ (u j : ℝ)) ∉ C := by
    intro hmem
    obtain ⟨x, hx⟩ :=
      (Submodule.mem_span_range_iff_exists_fun {c : ℝ // 0 ≤ c}).1 hmem
    have hreal : ∃ x : I → ℝ, (∀ i, 0 ≤ x i) ∧
        ∀ j, ∑ i, x i * (A i j : ℝ) = ((-u j : ℤ) : ℝ) := by
      refine ⟨fun i ↦ (x i : ℝ), fun i ↦ (x i).property, fun j ↦ ?_⟩
      have hj := congrFun hx j
      simpa only [Finset.sum_apply, Pi.smul_apply, ← Nonneg.coe_smul,
        smul_eq_mul, Pi.neg_apply, Int.cast_neg] using hj
    obtain ⟨D, hD, c, hc⟩ :=
      exists_nat_scaled_int_solution_of_nonneg_real A (fun j ↦ -u j) hreal
    exact hno ⟨D, hD, c, fun j ↦ by simpa only [mul_neg, neg_mul] using hc j⟩
  obtain ⟨f, hf, hfu⟩ := C.hyperplane_separation_point houtside
  have hpos : 0 < f (fun j ↦ (u j : ℝ)) := by
    simpa only [map_neg, neg_neg, neg_lt_zero] using hfu
  refine ⟨(f (fun j ↦ (u j : ℝ)))⁻¹ • f.toLinearMap, ?_, fun i ↦ ?_⟩
  · simp only [LinearMap.smul_apply, ContinuousLinearMap.coe_coe, smul_eq_mul]
    exact inv_mul_cancel₀ hpos.ne'
  · change 0 ≤ (f (fun j ↦ (u j : ℝ)))⁻¹ * f (fun j ↦ (A i j : ℝ))
    exact mul_nonneg (inv_nonneg.mpr hpos.le)
      (hf _ (PointedCone.subset_hull (Set.mem_range_self i)))

/-- A finite integral cone either contains a positive integer multiple of the
negative normalizing vector, or admits a linear functional which is
nonnegative on the generators and takes value one on that vector. -/
theorem exists_normalized_nonneg_linear_of_no_nat_certificate
    {I J : Type*} [Fintype I] [Fintype J]
    (A : I → J → ℤ) (u : J → ℤ)
    (hno : ¬ ∃ D : ℕ, 0 < D ∧ ∃ c : I → ℕ,
      ∀ j, ∑ i, (c i : ℤ) * A i j = -(D : ℤ) * u j) :
    ∃ L : (J → ℝ) →ₗ[ℝ] ℝ,
      L (fun j ↦ (u j : ℝ)) = 1 ∧
      ∀ i, 0 ≤ L (fun j ↦ (A i j : ℝ)) :=
  exists_normalized_nonneg_linear_of_no_nat_certificate_of_isClosed A u
    (isClosed_pointedCone_hull_range _) hno

end MatrixMultiplication.AuxiliarySeparation

end OAI
end

section
-- module Solutions.OAIQ683EF.cubical_sperner_prep
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

open Classical


/-
The Cubical Sperner's Lemma.
We mostly follow Kuhn 1960 "Some Combinatorial Lemmas in Topology"
-/

variable (SC : SpernerCube)
variable {n1 : ℕ}
variable {hn1 : n1 + 1 = SC.n}


lemma one_of_ABCD (I : Fin (n1 +1) → SC.G) :
    case_A SC I ∨ case_B SC I ∨ case_C SC I ∨ case_D SC I := by {
  by_cases h1 : case_D SC I
  exact Or.inr (Or.inr (Or.inr h1))
  unfold case_D at h1
  push Not at h1
  obtain ⟨j , ⟨ q, h2 ⟩⟩ := h1
  by_cases q0 : q = 0
  {
    apply Or.inl
    use j
    rwa [← q0]
  }
  by_cases qp : q = Fin.last SC.p
  {
    apply Or.inr (Or.inl _)
    use j
    intro k
    rwa [h2 k]
  }
  suffices h3 : case_C SC I by {
    simp only [h3, true_or, or_true]
  }
  use j, q
}


section simplex_properties


lemma monotone_1_of_simplex {m:ℕ } (I : Fin (m+1)→ SC.G) (hs : simplex SC m I) (i1 i2 : Fin (m+1))
    (h1 : i1 ≤ i2) : ∀ j, I i1 j ≤ I i2 j := by {
  intro j
  let f := fun i ↦ I i j
  have h2 := @Fin.monotone_iff_le_succ m _ _ f
  suffices h3 : Monotone f by exact (h3 h1)
  rw [h2]
  clear i1 i2 h1
  intro i1
  have h3 := (hs.2 i1.1 i1.2 j).1
  simp only [Fin.val_fin_le] at h3
  convert h3 <;> ext <;> simp [Fin.ofNat_eq_cast, Nat.mod_eq_of_lt]
}

lemma monotone_2_of_simplex {m:ℕ } (I : Fin (m+1)→ SC.G) (hs : simplex SC m I) (i1 i2 : Fin (m+1)) :
    i1 ≤ i2 ↔ ∀ j, I i1 j ≤ I i2 j := by {
  apply Iff.intro
  {
    intro h1 j
    apply monotone_1_of_simplex _ I hs i1 i2 h1
  }
  {
    intro h1
    by_contra h2
    have h3 : i1 ≠ i2 := ne_of_not_le h2
    apply h3
    apply hs.1
    apply funext
    intro j
    apply le_antisymm (h1 j)
    apply monotone_1_of_simplex _ _ hs i2 i1 (le_of_not_ge h2)
  }
}

lemma last_of_simplex {m: ℕ} I (hs : simplex SC m I) j :
    (I (Fin.last m) j).1 ≤ (I 0 j).1 + 1 := by {
  cases m
  simp only [Fin.last_zero, Fin.isValue, le_add_iff_nonneg_right, zero_le]
  rename_i m
  have h3 : 0 < m + 1 := by omega
  exact (hs.2 0 h3 j).2
}

lemma le_add_one_of_simplex {m: ℕ} I (hs : simplex SC m I) (i1 i2 : Fin (m+1)) j :
    (I i1 j).1 ≤ (I i2 j).1 + 1 := by {
  have h1 := last_of_simplex SC I hs j
  apply le_trans _ (le_trans h1 _)
  apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i1)
  apply Nat.add_le_add_right
  apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i2)
}

end simplex_properties


lemma p_ne_zero_of_cube {hn1 : n1 + 1 = SC.n}: Fin.last SC.p ≠ 0 := by {
  simp only [ne_eq, Fin.last_eq_zero_iff]
  intro h1
  let v : Fin SC.n → Fin (SC.p + 1) := fun _ ↦ 0
  have h3 : NeZero SC.n := by {
    rw [←hn1]
    exact instNeZeroNatHAdd_1
  }
  have h4 : v 0 = 0 := by {rfl}
  have h2 := (SC.rl_proper v).2 0
  simp only [Fin.val_zero, ne_eq, h1, Fin.val_eq_zero_iff, nonpos_iff_eq_zero] at h2
  exact h2.1 h4 (h2.2 h4)
}


section simplex_child


lemma insert_index_ne j a : @insert_index SC n1 hn1 j a ≠ j := by {
  apply Fin.ne_of_val_ne
  unfold insert_index
  by_cases hlt : a.val < j.val
  {
    simp only [hlt, ↓reduceIte]
    omega
  }
  {
    simp only [hlt, ↓reduceIte, ne_eq]
    omega
  }
}

lemma almost_surjective_of_insert_index (j : Fin (SC.n+1)) (a : Fin (SC.n+1)) (h : a ≠ j)
    : ∃ k : Fin (n1 + 1) , a = @insert_index SC n1 hn1 j k := by {
  unfold insert_index
  by_cases hlt : a.1 < j.1
  {
    use (Fin.ofNat _ a.1)
    have h2 : a.1 = (Fin.ofNat (n1 + 1) a.1) := by {
      rw [Fin.ofNat_eq_cast, Fin.val_cast_of_lt]
      rw [hn1]
      apply lt_of_lt_of_le hlt
      exact Fin.is_le j
    }
    simp only [← h2, hlt]
    rfl
  }
  {
    have h2 : j.1 < a.1 := by {
      have := Fin.val_ne_of_ne (id (Ne.symm h))
      omega
    }
    let a1 := a.1 - 1
    have h3 : a1 + 1 = a.1 := by {
      show a.1 - 1 + 1 = a.1
      omega
    }
    let a1f := Fin.ofNat (n1 + 1) a1
    use a1f
    ext
    have h4 : a1 < n1 +1 := by {
      have h5 := a.2
      show a.1 - 1 < n1 + 1
      omega
    }
    have h6 : a1f.1 = a1 := by {
      unfold a1f
      simp only [Fin.ofNat_eq_cast, Fin.val_natCast, Nat.mod_succ_eq_iff_lt, Nat.succ_eq_add_one]
      exact h4
    }
    have h5 : ¬ (a1f < j.1) := by {
      simp only [not_lt, h6]
      show j.1 ≤ a.1 - 1
      omega
    }
    simp only [h5, ↓reduceIte]
    rw [← h3, h6]
  }
}

lemma insert_index_strict_mono j : StrictMono (@insert_index SC n1 hn1 j) := by {
  intro a b h1
  have h2 : a.1 < b.1 := by {exact h1}
  have h21 : a.1 < b.1 + 1 := by omega
  unfold insert_index
  by_cases h3 : a.1 < j.1
  {
    by_cases h4 : b.1 < j.1
    repeat {
      simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, Fin.val_fin_lt, gt_iff_lt]
      assumption
    }
  }
  {
    by_cases h4 : b.1 < j.1
    {
      simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, gt_iff_lt]
      omega
    }
    {
      simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, gt_iff_lt]
      omega
    }
  }
}

lemma insert_index_inj j : Function.Injective (@insert_index SC n1 hn1 j) := by {
  apply StrictMono.injective
  apply insert_index_strict_mono
}


lemma delete_vertex_inj J {hs : simplex SC SC.n J} i1 i2
    (h1 : @delete_vertex SC n1 hn1 i1 J = @delete_vertex SC n1 hn1 i2 J ) : i1 = i2 := by {
  by_contra h2
  obtain ⟨k, h3 ⟩ := @almost_surjective_of_insert_index SC n1 hn1 i2 i1 h2
  apply @insert_index_ne SC n1 hn1 i1 k
  apply hs.1
  nth_rewrite 2 [h3]
  exact (congrFun h1) k
}

lemma delete_vertex_simplex J {hs : simplex SC SC.n J} i :
    simplex SC n1 (@delete_vertex SC n1 hn1 i J) := by {
  apply And.intro
  {
    intro k1 k2 h2
    apply insert_index_inj SC i
    apply hs.1 h2
  }
  {
    intro i2 hi2 j
    unfold delete_vertex
    apply And.intro
    {
      apply monotone_1_of_simplex SC J hs
      rw [StrictMono.le_iff_le]
      {
        simp only [Fin.ofNat_eq_cast]
        apply Fin.natCast_mono hi2
        exact Nat.le_add_right i2 1
      }
      apply insert_index_strict_mono
    }
    apply le_add_one_of_simplex SC J hs
  }
}

lemma delete_vertex_is_face J {hs : simplex SC SC.n J} i :
    is_face SC (@delete_vertex SC n1 hn1 i J) J := by {
  apply And.intro
  {
    apply delete_vertex_simplex
    exact hs
  }
  {
    apply And.intro hs
    intro c hc
    obtain ⟨ i2, hi2 ⟩ := hc
    use @insert_index SC n1 hn1 i i2
    exact hi2
  }
}

lemma is_id_of_strict_mono (m: ℕ ) (f : Fin m → Fin m) (hsm : StrictMono f)
    : ∀ k, f k = k := by {
  suffices h1 : ∀ (a : ℕ), ∀ k, k.1 < a → f k = k by {
    intro k
    exact h1 m k k.2
  }
  intro a
  induction' a with a ha
  {
    intro k h1
    omega
  }
  {
    have h1 : Function.Injective f := by {exact StrictMono.injective hsm}
    have h2 : Function.Surjective f := Finite.surjective_of_injective h1
    intro k hk
    have h3 j : j < k → f j = j := by {
      intro hj
      apply ha
      omega
    }
    by_cases h4 : f k < k
    apply h1 (h3 (f k) h4)
    simp only [not_lt] at h4
    apply le_antisymm _ h4
    obtain ⟨l, h9⟩ := h2 k
    suffices h8 : k ≤ l by {rwa [← hsm.le_iff_le, h9] at h8}
    by_contra! h6
    have h7 := h3 l h6
    rw [h9] at h7
    rw [h7] at h6
    exact (lt_self_iff_false l).mp h6
  }
}

lemma is_insert_index_of_strict_mono f (hsm : StrictMono f)
    : ∃ j, f = @insert_index SC n1 hn1 j := by {
  have h31 : Function.Injective f := by {exact hsm.injective}
  have hns : ∃ j, ∀ i, f i ≠ j := by {
    by_contra! h1
    have h2 : Function.Surjective f := by {exact h1 }
    have h5 : Function.Bijective f :=  And.intro h31 h2
    have h4 := Nat.card_eq_of_bijective f h5
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.add_right_cancel_iff] at h4
    rw [h4] at hn1
    simp only [Nat.add_eq_left, one_ne_zero] at hn1
  }
  obtain ⟨ j, hj⟩ := hns
  use j
  have h1 : ∀ k1, ∃ k2, f k1 = @insert_index SC n1 hn1 j k2 := by {
    intro k1
    apply almost_surjective_of_insert_index
    exact hj k1
  }
  obtain ⟨g, hg⟩ := axiomOfChoice h1
  have h2 : StrictMono g := by {
    intro k1 k2
    contrapose!
    intro h4
    rw [←hsm.le_iff_le, hg k1, hg k2]
    have h5 := @insert_index_strict_mono SC n1 hn1 j
    rw [h5.le_iff_le]
    exact h4
  }
  have h3 := is_id_of_strict_mono _ g h2
  ext1 k
  rw [hg k, h3 k]
}

lemma child_simplex_char (I : Fin (n1 +1) → SC.G) J {hs : simplex SC SC.n J}
    : is_face SC I J ↔ ∃ i, I = @delete_vertex SC n1 hn1 i J := by {
  apply Iff.intro
  {
    intro h1
    have h2 : ∃ (f : Fin (n1+1) → Fin (SC.n+1)), ∀ k, I k = J (f k) := by {
      have h2 := h1.2.2
      have h3 : ∀ k, ∃ j, I k = J j := by {
        intro k
        have h4 : I k ∈ Set.range I := by {
          exact Set.mem_range_self k
        }
        have h3 := h2 h4
        obtain ⟨j, hj⟩ := h2 h4
        use j
        exact hj.symm
      }
      apply axiom_of_choice h3
    }
    obtain ⟨f, hf ⟩ := h2
    have h31 : Function.Injective f := by {
      intro k1 k2 h2
      apply h1.1.1
      rw [hf k1, hf k2, h2]
    }
    have h3 : StrictMono f := by {
      apply Monotone.strictMono_of_injective _ h31
      intro k1 k2 h2
      rw [monotone_2_of_simplex SC J hs]
      rw [← hf k1, ← hf k2]
      rwa [←monotone_2_of_simplex SC I h1.1]
    }
    obtain ⟨j, hj⟩ := is_insert_index_of_strict_mono SC f h3
    use j
    ext k
    unfold delete_vertex
    rw [hf k, hj]
  }
  {
    intro h1
    obtain ⟨ i, hi⟩ := h1
    rw [hi]
    apply @delete_vertex_is_face SC _ _ J hs
  }
}

end simplex_child


section cases_ABCD

lemma insert_vertex I (v : SC.G) j :
    ∃ J, I = @delete_vertex SC n1 hn1 j J ∧ J j = v := by {
  have h1 : ∀ j2, ∃ w, (j2 = j → w = v)
      ∧ ∀ i, @insert_index SC n1 hn1 j i = j2 → I i = w := by {
    intro j2
    by_cases h1 : j2 = j
    {
      use v
      simp only [implies_true, true_and]
      intro i
      have h3 : @insert_index SC n1 hn1 j i ≠ j := by {apply insert_index_ne}
      simp only [h1, h3, IsEmpty.forall_iff]
    }
    {
      have h3 : ∃ i, j2 = @insert_index SC n1 hn1 j i := by {
        apply almost_surjective_of_insert_index
        exact h1
      }
      obtain ⟨ i, hi⟩ := h3
      use (I i)
      simp only [h1, IsEmpty.forall_iff, true_and]
      intro i2 h2
      congr!
      apply insert_index_inj SC j
      rw [h2, hi]
    }
  }
  obtain ⟨J, h2⟩ := axiomOfChoice h1
  use J
  apply And.intro
  {
    ext i
    exact (h2 (@insert_index SC n1 hn1 j i)).2 i rfl
  }
  exact (h2 j).1 rfl
}

lemma surround_index (j : Fin (SC.n + 1)) (i : Fin (n1 + 1)) (hij : i.1 + 1 = j.1 )
    (hj1 : j ≠ Fin.last SC.n): ((@insert_index SC n1 hn1 j i).1 + 1 = j.1
    ∧ j.1 + 1 = @insert_index SC n1 hn1 j (i+1)) := by {
  unfold insert_index
  have h2 : i.1 < j.1 := by omega
  have h3 : (i+1).1 = i.1 + 1 := by {
    refine Fin.val_add_one_of_lt ?_
    simp only [Nat.succ_eq_add_one]
    show i.1 < n1
    have h6 := Fin.val_lt_last hj1
    omega
  }
  apply And.intro
  {
    simp only [h2, ↓reduceIte]
    exact hij
  }
  simp only [h3, hij, lt_self_iff_false, ↓reduceIte]
}

lemma parent_injective I (hs : simplex SC n1 I) J j
    (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ∉ Set.range I)
    : Function.Injective J := by {
  have h5 j3 : j3 ≠ j → ∃ i3, j3 = @insert_index SC n1 hn1 j i3
    := by {apply almost_surjective_of_insert_index}
  intro j1 j2 h4
  have h7 j3 : J j3 = J j → j3 = j := by {
      intro h7
      by_contra h51
      apply h2
      obtain ⟨i3, hi3⟩ := h5 j3 h51
      use i3
      rw [←h7,h1,hi3]
      rfl
  }
  by_cases h8 : j1 = j
  {
    rw [h8, h7 j2]
    rw [←h8,h4]
  }
  by_cases h9 : j2 = j
  {
    rw [h9, h7 j1]
    rw [←h9,h4]
  }
  obtain ⟨i1, hi1⟩ := h5 j1 h8
  obtain ⟨i2, hi2⟩ := h5 j2 h9
  suffices h11 : i1 = i2 by {rw [hi1,hi2,h11] }
  apply hs.1
  rw [h1]
  unfold delete_vertex
  rw [← hi1,← hi2, h4]
}

lemma parent_simplex_case_BC I (hs : simplex SC n1 I) J
    (h1 : I = @delete_vertex SC n1 hn1 0 J) (h2 : J 0 ≠ I 0)
    (h3 : ∀ k, J 0 k ≤ I 0 k ∧ (I (Fin.last n1) k).1 ≤ (J 0 k).1 + 1) : is_face SC I J := by {
  suffices h4 : simplex SC SC.n J by {
    rw [child_simplex_char]
    use 0
    exact h4
  }
  have h4 : J 0 ∉ Set.range I := by {
    intro h5
    obtain ⟨i1, hi1⟩ := h5
    apply h2
    apply funext
    intro k
    apply le_antisymm (h3 k).1
    rw [←hi1]
    apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i1)
  }
  apply And.intro ( parent_injective SC I hs J 0 h1 h4)
  have h5 j2 : j2 < n1 + 1 →  J (Fin.ofNat _ (j2+1)) = I (Fin.ofNat _ j2) := by {
    rw [h1]
    unfold delete_vertex insert_index
    congr! with h7
    simp only [Fin.ofNat_eq_cast, Fin.val_zero, not_lt_zero, ↓reduceIte]
    rw [Fin.val_cast_of_lt, Fin.val_cast_of_lt h7]
    omega
  }
  intro j1 hj1 k1
  apply And.intro
  {
    rw [←hn1] at hj1
    rw [h5 j1 hj1]
    cases j1
    {
      simp only [Fin.ofNat_eq_cast, Fin.val_fin_le]
      exact (h3 k1).1
    }
    rename_i j2
    rw [h5 j2]
    apply monotone_1_of_simplex SC I hs
    simp only [Fin.ofNat_eq_cast]
    apply Fin.natCast_mono
    exact Nat.le_of_lt_succ hj1
    exact Nat.le_add_right j2 1
    exact Nat.lt_of_succ_lt hj1
  }
  {
    have h6 := h5 n1 (lt_add_one n1)
    have e1 : (Fin.ofNat (SC.n + 1) (n1 + 1) : Fin (SC.n + 1)) = Fin.last SC.n := by
      rw [← hn1]; simp [Fin.ofNat_eq_cast, Fin.natCast_eq_last]
    have e2 : (Fin.ofNat (n1 + 1) n1 : Fin (n1 + 1)) = Fin.last n1 := by
      simp [Fin.ofNat_eq_cast, Fin.natCast_eq_last]
    rw [e1, e2] at h6
    rw [congrFun h6 k1]
    exact (h3 k1).2
  }
}

lemma parent_simplex_case_AC I (hs : simplex SC n1 I) J j (hj : j = Fin.last SC.n)
    (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ≠ I (Fin.last n1))
    (h3 : ∀ k, I (Fin.last n1) k ≤ J j k ∧ (J j k).1 ≤ (I 0 k).1 + 1) : is_face SC I J := by {
  suffices h4 : simplex SC SC.n J by {
    rw [child_simplex_char]
    use j
    exact h4
  }
  have h4 : J j ∉ Set.range I := by {
    intro h5
    obtain ⟨i1, hi1⟩ := h5
    apply h2
    apply funext
    intro k
    apply le_antisymm _ (h3 k).1
    rw [←hi1]
    apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i1)
  }
  have h5 j2 : j2 < SC.n → J (Fin.ofNat _ j2) = I (Fin.ofNat _ j2) := by {
    intro h6
    rw [h1,hj]
    unfold delete_vertex insert_index
    congr!
    have h7 : (Fin.ofNat (n1+1) j2).1 < (Fin.last SC.n).1 := by {
      simp only [Fin.ofNat_eq_cast, Fin.val_last]
      rw [Fin.val_cast_of_lt]
      exact h6
      rwa [←hn1] at h6
    }
    simp only [h7,↓reduceIte]
    simp only [Fin.ofNat_eq_cast]
    rw [Fin.val_cast_of_lt, Fin.val_cast_of_lt]
    rwa [←hn1] at h6
    exact Nat.lt_add_right 1 h6
  }
  apply And.intro ( parent_injective SC I hs J j h1 h4)
  intro j1 hj1 k1
  apply And.intro
  {
    rw [h5 _ hj1]
    by_cases h12 : j1 + 1 < SC.n
    {
      rw [h5 _ h12]
      apply monotone_1_of_simplex SC I hs
      simp only [Fin.ofNat_eq_cast]
      apply Fin.natCast_mono
      apply Nat.le_of_lt_add_one
      rwa [hn1]
      exact Nat.le_add_right j1 1
    }
    have h16 : j1+1 = SC.n := by omega
    have h13 : Fin.ofNat _ j1 = Fin.last n1 := by {
      suffices h15 : j1 = n1 by {
        simp only [h15, Fin.ofNat_eq_cast, Fin.natCast_eq_last]
      }
      omega
    }
    have h14 : Fin.ofNat _ (j1+1) = j := by {
      rw [hj]
      simp only [h16, Fin.ofNat_eq_cast, Fin.natCast_eq_last]
    }
    rw [h13,h14]
    exact (h3 k1).1
  }
  {
    have h7 : J 0 = I 0 := by {
      have h6 := h5 0 (Nat.zero_lt_of_lt hj1)
      simp only [Fin.ofNat_eq_cast] at h6
      exact h6
    }
    rw [h7,←hj]
    exact (h3 k1).2
  }
}

lemma parent_simplex_case_D I (hs : simplex SC n1 I) J j i
    (hij : i.1 + 1 = j.1 ) (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ∉ Set.range I)
    (h3 : ∀ k, I i k ≤ J j k ∧ J j k ≤ I (i+1) k) : is_face SC I J := by {
  suffices h4 : simplex SC SC.n J by {
    rw [child_simplex_char]
    use j
    exact h4
  }
  have h5 j3 : j3 ≠ j → ∃ i3, j3 = @insert_index SC n1 hn1 j i3 := by {
    apply almost_surjective_of_insert_index
  }
  have h6 j3 : j3 ≠ j → ∃ i3, I i3 = J j3 := by {
    intro h7
    obtain ⟨i3, hi3⟩ := h5 j3 h7
    use i3
    rw [h1, hi3]
    rfl
  }
  apply And.intro (parent_injective SC I hs J j h1 h2)
  intro i2 h4 k2
  have h5 := h3 k2
  apply And.intro
  {
    simp only [Fin.ofNat_eq_cast, Fin.val_fin_le]
    rw [h1] at h5
    unfold delete_vertex at h5
    have h6 : (@insert_index SC n1 hn1 j i).1 + 1 = j := by {
      unfold insert_index
      have h7 : i.1 < j.1 := by omega
      simp only [h7, ↓reduceIte]
      exact hij
    }
    by_cases h8 : i2 = j.1
    {
      convert h5.2
      simp only [h8, Fin.cast_val_eq_self]
      have h11 : j ≠ Fin.last SC.n := by {
        suffices h12 : j.1 ≠ SC.n by exact Ne.symm (Fin.ne_of_val_ne (Ne.symm h12))
        rw [←h8]
        exact Nat.ne_of_lt h4
      }
      have h9 := @surround_index SC n1 hn1 j i hij h11
      rw [h8, h9.2]
      exact Fin.cast_val_eq_self (insert_index SC j (i + 1))
    }
    by_cases h9 : i2 + 1 = j.1
    {
      rw [←h9] at h6
      simp only [Nat.add_right_cancel_iff] at h6
      convert h5.1
      rw [←h6]
      simp only [Fin.cast_val_eq_self]
      rw [h9]
      simp only [Fin.cast_val_eq_self]
    }
    have h11 : ∃ i3, (Fin.ofNat _ i2) = @insert_index SC n1 hn1 j i3 := by {
      apply almost_surjective_of_insert_index
      intro h12
      apply h8
      rw [← h12]
      simp only [Fin.ofNat_eq_cast]
      rw [Fin.val_cast_of_lt]
      apply lt_trans h4 (lt_add_one SC.n)
    }
    have h12 : ∃ i3, (Fin.ofNat _ (i2+1)) = @insert_index SC n1 hn1 j i3 := by {
      apply almost_surjective_of_insert_index
      intro h12
      apply h9
      rw [← h12]
      simp only [Fin.ofNat_eq_cast]
      rw [Fin.val_cast_of_lt]
      omega
    }
    simp only [Fin.ofNat_eq_cast] at h11 h12
    obtain ⟨i3, hi3⟩ := h11
    obtain ⟨i4, hi4⟩ := h12
    rw [hi3, hi4]
    suffices h21 : I i3 k2 ≤ I i4 k2 by {rwa [h1] at h21}
    apply monotone_1_of_simplex SC I hs
    have h21 : StrictMono (@insert_index SC n1 hn1 j) := by {
      apply insert_index_strict_mono
    }
    rw [←h21.le_iff_le]
    rw [←hi3, ← hi4]
    refine (Fin.natCast_le_natCast ?_ h4).mpr ?_
    exact Nat.le_of_succ_le h4
    exact Nat.le_succ i2
  }
  {
    have h11 : (J (Fin.last SC.n) k2).1 ≤ (I (Fin.last n1) k2).1 := by {
      simp only [Fin.val_fin_le]
      by_cases h12 : Fin.last SC.n = j
      {
        rw [h12]
        apply le_trans h5.2
        apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last _)
      }
      obtain ⟨ i3, hi3⟩ := h6 _ h12
      rw [←hi3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last _)
    }
    have h13 := last_of_simplex SC I hs k2
    apply le_trans h11 (le_trans h13 _)
    simp only [add_le_add_iff_right, Fin.val_fin_le]
    by_cases h14 : 0 = j
    {
      rw [h14]
      apply le_trans _ h5.1
      apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le _)
    }
    {
      obtain ⟨i3, hi3⟩ := h6 _ h14
      rw [← hi3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le _)
    }
  }
}


lemma ccc_add {m} I (hs : simplex SC m I) (i1 i2 i3) (h1 : i1 ≤ i2 ∧ i2 ≤ i3) :
    coord_change_count SC (I i1) (I i3) =
    coord_change_count SC (I i1) (I i2) + coord_change_count SC (I i2) (I i3) := by {
  unfold coord_change_count
  rw [←Finset.card_union_of_disjoint]
  congr
  apply Finset.ext_iff.mpr
  intro k2
  simp only [ne_eq, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  rw [←Decidable.not_and_iff_not_or_not]
  apply Iff.intro
  {
    intro h3 h4
    apply h3
    rw [h4.1, h4.2]
  }
  {
    intro h2 h3
    apply h2
    have h4 := monotone_1_of_simplex SC I hs i1 i2 h1.1 k2
    have h5 := monotone_1_of_simplex SC I hs i2 i3 h1.2 k2
    rw [h3] at h4 ⊢
    suffices h1 : I i3 k2 = I i2 k2 by exact ⟨h1, Eq.symm h1⟩
    exact Fin.le_antisymm h4 h5
  }
  {
    apply Finset.disjoint_filter.mpr
    intro k1 hk1 h2 h3
    apply h3
    have h4 : ∀ k, I i1 k ≤ I i2 k :=  monotone_1_of_simplex SC I hs i1 i2 h1.1
    have h5 : I i1 k1 < I i2 k1 := lt_of_le_of_ne (h4 k1) h2
    have h6 : (I i3 k1).1 ≤ (I i1 k1).1 + 1 := by {
      apply le_add_one_of_simplex _ _ hs
    }
    apply le_antisymm ( monotone_1_of_simplex SC I hs i2 i3 h1.2 k1)
    apply le_trans h6 h5
  }
}

lemma ccc_pos {m} I (hs : simplex SC m I) i1 i2 (h1 : i1 ≠ i2)
    : 0 < coord_change_count SC (I i1) (I i2) := by {
  unfold coord_change_count
  by_contra! h2
  apply h1
  apply hs.1
  simp only [ne_eq, nonpos_iff_eq_zero, Finset.card_eq_zero] at h2
  apply funext
  intro k
  rw [Finset.filter_eq_empty_iff] at h2
  simp only [Finset.mem_univ, Decidable.not_not, forall_const] at h2
  apply h2
}

lemma ccc_fun_strict_mono {m} I (hs : simplex SC m I) :
    StrictMono (ccc_fun SC I) := by {
  intro i1 i2 h1
  unfold ccc_fun
  simp only [Fin.mk_lt_mk]
  have h3 : 0 ≤ i1 ∧ i1 ≤ i2 := ⟨ (Fin.zero_le i1), (Fin.le_of_lt h1) ⟩
  rw [ccc_add SC I hs 0 i1 i2 h3]
  simp only [lt_add_iff_pos_right, gt_iff_lt]
  apply ccc_pos SC I hs _ _ $ Fin.ne_of_lt h1
}

lemma ccc_fun_is_insert_index I (hs : simplex SC n1 I) :
    ∃ j, ccc_fun SC I = @insert_index SC n1 hn1 j := by {
  apply is_insert_index_of_strict_mono
  apply ccc_fun_strict_mono SC I hs
}



lemma ccc_fun_case_D_iff {m} I (hs : simplex SC m I) :
    case_D SC I ↔ ccc_fun SC I (Fin.last m) = Fin.last SC.n := by {
  have h1 : (ccc_fun SC I (Fin.last m) = Fin.last SC.n) ↔ ∀ k, I 0 k ≠ I (Fin.last m) k  := by {
    unfold ccc_fun coord_change_count
    rw [Fin.mk.inj_iff]
    have h3 : SC.n = Fintype.card (Fin SC.n) := by {exact Eq.symm (Fintype.card_fin SC.n)}
    simp only [ne_eq, Fin.val_last]
    nth_rewrite 7 [h3]
    rw [Finset.card_eq_iff_eq_univ, Finset.eq_univ_iff_forall]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  }
  apply Iff.trans _ h1.symm
  unfold case_D
  apply Iff.intro
  {
    intro h2 k1
    obtain ⟨i2, hi2⟩ := h2 k1 (I 0 k1)
    intro h3
    apply hi2
    apply le_antisymm
    {
      rw [h3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i2)
    }
    exact monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i2) k1
  }
  {
    contrapose!
    intro h2
    obtain ⟨k2, ⟨q, hq⟩ ⟩ := h2
    use k2
    rw [hq, hq]
  }
}

lemma last_eq_first_add_one J (hs : simplex SC SC.n J)
    : ∀ k, (J (Fin.last SC.n) k).1 = (J 0 k).1 + 1 := by {
  have h3 : ∀ j3, ccc_fun SC J j3 = j3 := by {
    apply is_id_of_strict_mono
    apply ccc_fun_strict_mono SC J hs
  }
  have h2 := (ccc_fun_case_D_iff SC J hs).mpr (h3 _)
  unfold case_D at h2
  intro k
  apply le_antisymm  (last_of_simplex SC J hs k)
  apply Nat.add_one_le_of_lt
  obtain ⟨j1, hj1⟩ := h2 k (J 0 k)
  have h4 := monotone_1_of_simplex SC J hs _ _ (Fin.le_last j1) k
  apply lt_of_lt_of_le _ h4
  apply lt_of_le_of_ne (monotone_1_of_simplex SC J hs _ _ (Fin.zero_le j1) k) hj1.symm
}

lemma delete_vertex_ccc_fun_match J (hs : simplex SC SC.n J) j1 j2
    ( h1 : ccc_fun SC (@delete_vertex SC n1 hn1 j1 J) = @insert_index SC n1 hn1 j2)
    : (j1 = 0 → j2 = Fin.last SC.n) ∧ (j1 ≠ 0 → j1 = j2) := by {
  let I := @delete_vertex SC n1 hn1 j1 J
  have hsI : simplex SC n1 I := by {
    suffices h2 : is_face SC I J by { exact h2.1}
    rw [@child_simplex_char SC n1 hn1 I J hs]
    use j1
  }
  have scnpos : 0 < SC.n := by omega
  by_cases h4 : j1 = 0
  {
    simp only [h4, forall_const, ne_eq, not_true_eq_false, IsEmpty.forall_iff, and_true]
    have h5 : I 0 = J 1 := by {
      unfold I delete_vertex insert_index
      congr!
      rw [h4]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, zero_add]
      simp only [Fin.val_one']
      refine Eq.symm (Nat.mod_eq_of_lt ?_)
      exact Nat.lt_add_of_pos_left scnpos
    }
    symm
    by_contra h6
    obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 _ _ h6
    have h8 : (ccc_fun SC I i1).1 = SC.n := by {
      unfold I
      rw [h1, ← hi1]
      simp only [Fin.val_last]
    }
    unfold ccc_fun at h8
    simp only [h5] at h8
    unfold I delete_vertex at h8
    let c2 := coord_change_count SC (J 0) (J 1)
    have c2pos : 0 < c2 := by {
      apply ccc_pos _ _ hs
      simp only [ne_eq, Fin.zero_eq_one_iff, Nat.add_eq_right]
      omega
    }
    let j3 := @insert_index SC n1 hn1 j1 i1
    have h9 : (ccc_fun SC J j3).1 = c2 + SC.n:= by {
      simp only [← h8]
      apply ccc_add SC J hs
      simp only [Fin.zero_le, true_and]
      suffices h9 : j3 ≠ j1 by {
        rw [h4] at h9
        exact Fin.one_le_of_ne_zero h9
      }
      apply insert_index_ne
    }
    have h10 : c2 + SC.n ≤ SC.n := by {
      rw [←h9]
      exact Fin.is_le (ccc_fun SC J j3)
    }
    simp only [add_le_iff_nonpos_left, nonpos_iff_eq_zero] at h10
    omega
  }
  simp only [h4, IsEmpty.forall_iff, ne_eq, not_false_eq_true, forall_const, true_and]
  have h2 : I 0 = J 0 := by {
    unfold I delete_vertex
    congr!
    unfold insert_index
    simpa only [Fin.val_zero, Fin.val_pos_iff, zero_add, Fin.mk_eq_zero,
        ite_eq_left_iff, not_lt,Fin.le_zero_iff, one_ne_zero, imp_false]
  }
  have h3 : ∀ j3, ccc_fun SC J j3 = j3 := by {
    apply is_id_of_strict_mono
    apply ccc_fun_strict_mono SC J hs
  }
  symm
  by_contra h5
  obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 _ _ h5
  have h6 : ccc_fun SC I i1 = ccc_fun SC J j2 := by {
    unfold ccc_fun
    simp [h2]
    congr
    rw [hi1]
    rfl
  }
  rw [h1, h3 j2] at h6
  contrapose h6
  apply insert_index_ne
}

lemma case_D_iff_not_end_1 I (hs : simplex SC n1 I) j
    (h1 : ccc_fun SC I = @insert_index SC n1 hn1 j) :
    case_D SC I ↔ j ≠ 0 ∧ j ≠ Fin.last SC.n := by {
  rw [ccc_fun_case_D_iff SC I hs, h1]
  have h2 : j ≠ 0 := by {
    intro h3
    apply @insert_index_ne SC n1 hn1 j 0
    rw [←h1, h3]
    unfold ccc_fun coord_change_count
    simp only [ne_eq, not_true_eq_false, Finset.filter_false, Finset.card_empty, Fin.zero_eta]
  }
  simp only [ne_eq, h2, not_false_eq_true, true_and]
  apply Iff.intro
  {
    intro h3 h4
    apply @insert_index_ne SC n1 hn1 j (Fin.last n1)
    rw [h3,h4]
  }
  {
    intro h3
    have h32 : Fin.last SC.n ≠ j := fun a ↦ h3 (Eq.symm a)
    obtain ⟨i2, hi2⟩  := @almost_surjective_of_insert_index SC n1 hn1 j (Fin.last SC.n) h32
    apply le_antisymm
    exact Fin.le_last (insert_index SC j (Fin.last n1))
    rw [hi2]
    have h4 := @insert_index_strict_mono SC n1 hn1 j
    rw [h4.le_iff_le]
    exact Fin.le_last i2
  }
}

lemma case_D_iff_not_end_2 J (hs : simplex SC SC.n J) j :
    case_D SC (@delete_vertex SC n1 hn1 j J) ↔ j ≠ 0 ∧ j ≠ Fin.last SC.n := by {
  let I := @delete_vertex SC n1 hn1 j J
  have hsI : simplex SC n1 I := by {
    suffices h2 : is_face SC I J by exact h2.1
    rw [@child_simplex_char SC n1 hn1 I J hs]
    use j
  }
  obtain ⟨j2, hj2⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hsI
  have h1 := @delete_vertex_ccc_fun_match SC n1 hn1 J hs j j2 hj2
  by_cases h2 : j = 0
  {
    rw [ccc_fun_case_D_iff SC I hsI]
    simp only [h2, ne_eq, not_true_eq_false, Fin.zero_eq_last_iff, false_and, iff_false]
    rw [←h1.1 h2, hj2]
    apply insert_index_ne
  }
  rw [@case_D_iff_not_end_1 SC n1 hn1 I hsI]
  rw [hj2, ← h1.2 h2]
}

lemma same_delete_index_eq_iff J1 J2 j
    (h1 : @delete_vertex SC n1 hn1 j J1 = @delete_vertex SC n1 hn1 j J2)
    : J1 = J2 ↔ J1 j = J2 j := by {
  apply Iff.intro (fun a ↦ congrFun a j)
  intro h2
  ext j2
  by_cases h3 : j2 = j
  rw [h3,h2]
  obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 j j2 h3
  rw [hi1]
  exact congrFun h1 i1
}


lemma case_D_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h1 : case_D SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 2 := by {
  obtain ⟨ j1, hj1 ⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hs
  have h2 : j1 ≠ 0 ∧ j1 ≠ Fin.last SC.n := by {
    rw [←case_D_iff_not_end_1 SC I hs j1 hj1]
    exact h1
  }
  have h3 : ∃ (i1: Fin (n1 + 1)), i1.1 + 1 = j1.1 := by {
    obtain ⟨a, ha⟩ := Fin.exists_succ_eq_of_ne_zero h2.1
    rw [← ha]
    simp only [Fin.val_succ, Nat.add_right_cancel_iff]
    use ⟨ a.1, by {rw [hn1]; exact a.2}⟩
  }
  obtain ⟨ i1, hi1⟩ := h3
  have h32 : i1 ≤ i1 + 1 := by {
    refine Fin.le_of_lt ?_
    refine Fin.lt_add_one_iff.mpr ?_
    show i1.1 < n1
    have h3 := Fin.val_lt_last h2.2
    omega
  }
  have h11 := @surround_index SC n1 hn1 j1 i1 hi1 h2.2
  have h12 : @insert_index SC n1 hn1 j1 i1 ≤ j1 ∧ j1 ≤ @insert_index SC n1 hn1 j1 (i1+1) := by {
    rw [Fin.le_def, Fin.le_def, ←h11.2]
    apply And.intro
    rw [←h11.1]
    apply Nat.le_add_right
    apply Nat.le_add_right
  }
  have h3 : coord_change_count SC (I i1) (I (i1+1)) = 2 := by {
    have h3 : (@insert_index SC n1 hn1 j1 i1).1 + 2
        = (@insert_index SC n1 hn1 j1 (i1 +1)).1 := by {
      rw [← h11.2, ←h11.1]
    }
    have h4 : (ccc_fun SC I (i1+1)).1 = (ccc_fun SC I i1).1
        + coord_change_count SC (I i1) (I (i1 + 1)) := by {
      apply ccc_add SC I hs
      simp only [Fin.zero_le, true_and, h32]
    }
    rw [← hj1, h4 ] at h3
    simp only [Nat.add_left_cancel_iff] at h3
    exact h3.symm
  }
  have h4 : ∃ k1, ∃ k2, k1 ≠ k2 ∧ {k | I i1 k ≠ I (i1 +1) k} = {k1, k2} := by {
    unfold coord_change_count at h3
    rw [Finset.card_eq_two] at h3
    convert h3
    simp only [ne_eq]
    rw [←Finset.coe_eq_pair]
    simp only [Finset.coe_filter, Finset.mem_univ, true_and]
  }
  obtain ⟨k1, ⟨k2, h4⟩ ⟩ := h4
  have hk1 : I i1 k1 ≠ I (i1+1) k1 := by {
    have h5 := Set.mem_insert k1 {k2}
    rwa [←h4.2] at h5
  }
  have hk2 : I i1 k2 ≠ I (i1+1) k2 := by {
    have h5 : k2 ∈ ({k1, k2} : Set _) := Set.mem_insert_of_mem k1 rfl
    rwa [←h4.2] at h5
  }
  have h5 k3 : I i1 k3 ≠ I (i1+1) k3 → ∃ J3,
      I = @delete_vertex SC n1 hn1 j1 J3 ∧ is_face SC I J3 ∧ J3 j1 k3 ≠ I i1 k3 := by {
    intro h21
    let ins : SC.G := fun k ↦ if k = k3 then I (i1 + 1) k else I i1 k
    obtain ⟨J3, hJ3⟩ := @insert_vertex SC n1 hn1 I ins j1
    have h6 : ∀ k, I i1 k ≤ ins k ∧ ins k ≤ I (i1+1) k := by {
      intro k
      unfold ins
      have h13 : I i1 k3 ≤ I (i1+1) k3 := monotone_1_of_simplex SC I hs _ _ h32 k3
      by_cases h12 : k = k3
      simp only [h12, ↓reduceIte, le_refl, and_true, ge_iff_le]
      exact monotone_1_of_simplex SC I hs _ _ h32 k3
      simp only [h12, ↓reduceIte, le_refl, true_and, ge_iff_le]
      exact monotone_1_of_simplex SC I hs _ _ h32 k
    }
    have h22 : J3 j1 k3 ≠ I i1 k3 := by {
      rw [hJ3.2]
      unfold ins
      simp only [↓reduceIte, ne_eq]
      exact h21.symm
    }
    have h23 : ∃ k4, k3 ≠ k4 ∧ I i1 k4 ≠ I (i1+1) k4 := by {
      by_cases h24 : k3 = k1
      use k2
      rw [h24]
      apply And.intro h4.1 hk2
      use k1
    }
    have h7 : ins ∉ Set.range I := by {
      intro h9
      obtain ⟨i2,hi2⟩ := h9
      rw [forall_and, ← hi2] at h6
      rw [← monotone_2_of_simplex _ _ hs,← monotone_2_of_simplex _ _ hs] at h6
      have h13 : i2 = i1 ∨ i2 = i1 + 1 := by {
        refine (WCovBy.le_and_le_iff ?_).mp h6
        apply And.intro h32
        intro i3 h33
        simp only [not_lt]
        exact Fin.add_one_le_of_lt h33
      }
      cases' h13 with h13 h13
      apply h22
      rw [hJ3.2, ←hi2, h13]
      obtain ⟨k4, hk4⟩ := h23
      apply hk4.2
      rw [←h13, hi2]
      unfold ins
      simp only [right_eq_ite_iff]
      intro h33
      exact False.elim $ hk4.1 h33.symm
    }
    use J3
    apply And.intro hJ3.1 (And.intro _ h22)
    apply @parent_simplex_case_D SC n1 hn1 I hs J3 _ _ hi1 hJ3.1
    rwa [hJ3.2]
    rwa [hJ3.2]
  }
  obtain ⟨J1, hJ1⟩ := h5 k1 hk1
  obtain ⟨J2, hJ2⟩ := h5 k2 hk2
  have h6 J3 : I = @delete_vertex SC n1 hn1 j1 J3 → is_face SC I J3
    → ∀ k, I i1 k ≤ J3 j1 k ∧ J3 j1 k ≤ I (i1+1) k := by {
    intro h14 h13 k3
    rw [h14]
    apply And.intro
    apply monotone_1_of_simplex SC J3 h13.2.1 _ _ h12.1
    apply monotone_1_of_simplex SC J3 h13.2.1 _ _ h12.2
  }
  have h7 J3 k3 : I = @delete_vertex SC n1 hn1 j1 J3 ∧ is_face SC I J3 ∧ J3 j1 k3 ≠ I i1 k3
      → J3 j1 k3 = I (i1+1) k3 ∧ ∀ k4, k3 ≠ k4 → J3 j1 k4 = I i1 k4 := by {
    intro h9
    have h6 := h6 J3 h9.1 h9.2.1
    have h31 := h3
    rw [h9.1] at h31
    have h21 := ccc_add SC J3 h9.2.1.2.1 _ _ _ h12
    unfold delete_vertex at h31
    rw [h31] at h21
    have h22 c1 c2 : 2 = c1 + c2 → 0 < c2 → c1 ≤ 1 := by omega
    have h23 : coord_change_count SC (I i1) (J3 j1) ≤ 1 := by {
      rw [h9.1]
      apply h22 _ _ h21
      apply ccc_pos SC
      exact h9.2.1.2.1
      symm
      apply insert_index_ne
    }
    apply And.intro
    {
      apply le_antisymm (h6 k3).2
      rw [Fin.le_def]
      have h24 := le_add_one_of_simplex SC I hs (i1+1) i1 k3
      apply le_trans h24
      apply Fin.val_add_one_le_of_lt (lt_of_le_of_ne (h6 k3).1 h9.2.2.symm)
    }
    intro k4 hk4
    contrapose! h23
    refine Finset.one_lt_card_iff.mpr ?_
    use k3, k4
    simp only [ne_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    exact And.intro h9.2.2.symm ( And.intro h23.symm hk4)
  }
  refine Finset.card_eq_two.mpr ?_
  use J1, J2
  apply And.intro
  {
    have h71 := (h7 J1 k1 hJ1).2 k2 h4.1
    intro h9
    apply hJ2.2.2
    rw [←h9, h71]
  }
  apply subset_antisymm
  {
    intro J3
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    intro hJ3
    have h14 := (@child_simplex_char SC n1 hn1 I J3 hJ3.2.1).mp hJ3
    obtain ⟨j2, hj2⟩ := h14
    rw [hj2] at hj1
    have h13 := @delete_vertex_ccc_fun_match SC n1 hn1 J3 hJ3.2.1 j2 j1 hj1
    have h15 := @case_D_iff_not_end_2 SC n1 hn1 J3 hJ3.2.1 j2
    rw [←hj2] at h15
    have h16 : j2 = j1 := h13.2 (h15.mp h1).1
    rw [h16] at hj2
    rw [same_delete_index_eq_iff SC J3 J1 j1, same_delete_index_eq_iff SC J3 J2 j1]
    have h71 := h7 J1 k1 hJ1
    have h72 := h7 J2 k2 hJ2
    have h18 : ∃ k5, J3 j1 k5 ≠ I i1 k5 := by {
      suffices h19 : J3 j1 ≠ I i1 by exact Function.ne_iff.mp h19
      intro h19
      apply @insert_index_ne SC n1 hn1 j1 i1
      apply hJ3.2.1.1
      rw [h19, hj2]
      rfl
    }
    obtain ⟨k5, hk5⟩ := h18
    have h73 := h7 J3 k5 ⟨hj2, ⟨ hJ3, hk5⟩ ⟩
    clear h15 h13
    have h19 : k5 = k1 ∨ k5 = k2 := by {
      have h21 : I i1 k5 ≠ I (i1+1) k5 := by {
        rw [←h73.1]
        exact hk5.symm
      }
      exact h4.2.subset h21
    }
    have h20 (J4 : _ → SC.G) : (J4 j1 k5 = I (i1+1) k5 ∧ ∀ k4, k5 ≠ k4 → J4 j1 k4 = I i1 k4)
        → J3 j1 = J4 j1:= by {
      intro h21
      apply funext
      intro k6
      by_cases h22 : k5 = k6
      rw [←h22,h21.1,h73.1]
      rw [h21.2 k6 h22, h73.2 k6 h22]
    }
    cases h19
    left
    rename_i h21
    apply h20
    rwa [h21]
    right
    rename_i h21
    apply h20
    rwa [h21]
    rw [←hJ2.1, ←hj2]
    any_goals exact hn1
    rw [←hJ1.1, ←hj2]
  }
  {
    refine Finset.insert_subset ?_ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hJ1.2.1
    simp only [Finset.singleton_subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hJ2.2.1
  }
}


lemma unique_const_ABC {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) k1 q1
    (h1 : ∀ i, I i k1 = q1): ∀ k2, k1 ≠ k2 → I 0 k2 ≠ I (Fin.last n1) k2 := by {
  intro k2 h3 h2
  let s : Finset (Fin SC.n) := {i | I 0 i ≠ I (Fin.last n1) i}
  have h4 : n1 ≤ s.card := by {
    obtain ⟨j, hj⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hs
    show n1 ≤ (ccc_fun SC I (Fin.last n1)).1
    rw [hj]
    unfold insert_index
    simp only [Fin.val_last]
    by_cases h11 : n1 < j.1
    simp only [h11, ↓reduceIte, le_refl]
    simp only [h11, ↓reduceIte, le_add_iff_nonneg_right, zero_le]
  }
  have h6 : 2 ≤ sᶜ.card := by {
    show 1 < sᶜ.card
    rw [Finset.one_lt_card]
    use k2
    unfold s
    simp only [ne_eq, Finset.compl_filter, Decidable.not_not, Finset.mem_filter,
        Finset.mem_univ,h2, and_self, true_and]
    use k1
    apply And.intro _ h3.symm
    rw [h1,h1]
  }
  have h7 := add_le_add h4 h6
  simp only [Finset.card_add_card_compl, Fintype.card_fin] at h7
  rw [←hn1,add_le_add_iff_left] at h7
  simp only [Nat.not_ofNat_le_one] at h7
}


lemma case_AC_ex_unique I (hs : simplex SC n1 I) k1 q
    (hABC : ∀ i, I i k1 = q) (hAC : q ≠ Fin.last SC.p)
    : ∃! J, I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J ∧ is_face SC I J := by {
  have h1 k2 : I 0 k2 ≠ Fin.last SC.p := by {
    intro h11
    have h12 : k1 ≠ k2 := by {
      intro h13
      apply hAC
      rw [←hABC 0,h13,h11]
    }
    apply @unique_const_ABC SC n1 hn1 I hs k1 q hABC k2 h12
    apply le_antisymm
    apply monotone_1_of_simplex SC I hs
    exact Fin.zero_le (Fin.last n1)
    rw [h11]
    exact Fin.le_last (I (Fin.last n1) k2)
  }
  let ins2 : SC.G := fun k ↦ (I 0 k) + 1
  have h2 k : (ins2 k).1 = (I 0 k).1 + 1 := by {
    apply Fin.val_add_one_of_lt
    rw [Fin.lt_last_iff_ne_last]
    exact h1 k
  }
  obtain ⟨J1, hJ1⟩ := @insert_vertex SC n1 hn1 I ins2 (Fin.last SC.n)
  have h3 : J1 (Fin.last SC.n) ≠ I (Fin.last n1) := by {
    intro h12
    have h11 : I 0 k1 = I 0 k1 + 1 := by {
      show I 0 k1 = ins2 k1
      rw [←hJ1.2, h12,hABC,hABC]
    }
    simp only [left_eq_add, Fin.one_eq_zero_iff, Nat.add_eq_right] at h11
    apply @p_ne_zero_of_cube SC n1 hn1
    simp only [Fin.last_eq_zero_iff, h11]
  }
  have h4 : is_face SC I J1 := by {
    apply parent_simplex_case_AC SC I hs J1 (Fin.last SC.n) rfl hJ1.1 h3
    intro k2
    rw [hJ1.2]
    apply And.intro
    {
      rw [Fin.le_def, h2 k2]
      apply le_add_one_of_simplex SC I hs
    }
    rw [h2 k2]
  }
  use J1
  simp only
  apply And.intro (And.intro hJ1.1 h4)
  intro J2 hJ2
  rw [@same_delete_index_eq_iff SC n1 hn1 _ _ _ (hJ2.1.symm.trans hJ1.1)]
  rw [hJ1.2]
  apply funext
  intro k1
  ext
  have h5 := last_eq_first_add_one SC J2 hJ2.2.2.1 k1
  rw [h5, h2 k1]
  suffices h6 : I 0 = J2 0 by {rw [h6]}
  rw [hJ2.1]
  unfold delete_vertex insert_index
  congr!
  simp only [Fin.val_zero, Fin.val_last, zero_add, ite_eq_left_iff,
    not_lt, nonpos_iff_eq_zero,one_ne_zero, imp_false]
  rw [←hn1]
  omega
}

lemma case_B_not_last I (h1 : case_B SC I) J
    (h2 : I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J ∧ is_face SC I J) : False := by {
  have h3 := last_eq_first_add_one SC J h2.2.2.1
  obtain ⟨k1, hk1⟩ := h1
  have h4 : I 0 = J 0 := by {
    rw [h2.1]
    unfold delete_vertex insert_index
    congr!
    simp only [Fin.val_zero, Fin.val_last, zero_add, ite_eq_left_iff,
        not_lt, nonpos_iff_eq_zero,one_ne_zero, imp_false]
    rw [←hn1]
    omega
  }
  have h5 := (J (Fin.last SC.n) k1).is_le
  rw [h3 k1,←h4,hk1 0] at h5
  contrapose! h5
  exact lt_add_one SC.p
}


lemma case_BC_ex_unique I (hs : simplex SC n1 I) k1 q
    (hABC : ∀ i, I i k1 = q) (hBC : q ≠ 0)
    : ∃! J, I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J := by {
  have h1 k2 : I (Fin.last n1) k2 ≠ 0 := by {
    intro h11
    have h12 : k1 ≠ k2 := by {
      intro h13
      apply hBC
      rw [←hABC (Fin.last n1),h13,h11]
    }
    apply @unique_const_ABC SC n1 hn1 I hs k1 q hABC k2 h12
    apply le_antisymm
    apply monotone_1_of_simplex SC I hs
    exact Fin.zero_le (Fin.last n1)
    rw [h11]
    exact Fin.zero_le (I 0 k2)
  }
  let ins2 : SC.G := fun k ↦ (I (Fin.last n1) k) - 1
  have h22 k := Fin.val_sub_one_of_ne_zero (h1 k)
  have h21 k : (ins2 k).1 + 1 = (I (Fin.last n1) k).1  := by {
    rw [h22]
    apply Nat.sub_one_add_one ( Fin.val_ne_zero_iff.mpr (h1 k))
  }
  obtain ⟨J1, hJ1⟩ := @insert_vertex SC n1 hn1 I ins2 0
  have h3 : J1 0 ≠ I 0 := by {
    intro h12
    have h11 : (ins2 k1).1 + 1 = ins2 k1 := by {
      rw [h21 k1, hABC, ←hJ1.2,h12,hABC]
    }
    simp only [Nat.add_eq_left, one_ne_zero] at h11
  }
  have h4 : is_face SC I J1 := by {
    apply parent_simplex_case_BC SC I hs J1 hJ1.1 h3
    intro k2
    rw [hJ1.2]
    apply And.intro
    rw [Fin.le_def, ←add_le_add_iff_right 1, h21 k2]
    exact le_add_one_of_simplex SC I hs (Fin.last n1) 0 k2
    rw [h21 k2]
  }
  use J1
  simp only
  apply And.intro (And.intro hJ1.1 h4)
  intro J2 hJ2
  rw [@same_delete_index_eq_iff SC n1 hn1 _ _ _ (hJ2.1.symm.trans hJ1.1), hJ1.2]
  apply funext
  intro k1
  ext
  have h5 := last_eq_first_add_one SC J2 hJ2.2.2.1 k1
  have h6 : I (Fin.last n1) = J2 (Fin.last SC.n) := by {
    rw [hJ2.1]
    unfold delete_vertex insert_index
    simp only [Fin.val_last, Fin.val_zero, not_lt_zero, ↓reduceIte]
    congr!
  }
  rw [←h6, ←h21 k1] at h5
  omega
}

lemma zero_ne_last {hn1 : n1 + 1 = SC.n} : 0 ≠ Fin.last SC.n := by {
  simp only [ne_eq, Fin.zero_eq_last_iff]
  rw [←hn1]
  omega
}

lemma case_A_not_zero I (h1 : case_A SC I) J
    (h2 : I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J) : False := by {
  have h3 := last_eq_first_add_one SC J h2.2.2.1
  obtain ⟨k1, hk1⟩ := h1
  have h4 : I (Fin.last n1) = J (Fin.last SC.n) := by {
    rw [h2.1]
    unfold delete_vertex insert_index
    simp only [Fin.val_last, Fin.val_zero, not_lt_zero, ↓reduceIte]
    congr!
  }
  apply Nat.zero_ne_add_one (J 0 k1).1
  rw [←h3 k1,← h4,hk1]
  rfl
}



lemma case_ABC_count_disj {hn1 : n1 + 1 = SC.n} I k1 q
    (hABC : ∀ i, I i k1 = q) : Finset.card { J | is_face SC I J}
    = Finset.card {J | I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J}
    + Finset.card {J | I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J ∧ is_face SC I J} := by {
  have hnd : ¬ case_D SC I := by {
    contrapose! hABC
    exact hABC k1 q
  }
  rw [←Finset.card_union_of_disjoint]
  congr
  ext J
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  apply Iff.intro
  {
    intro h1
    simp only [h1, and_true]
    rw [child_simplex_char] at h1
    obtain ⟨j1, hj1⟩ := h1
    have h2 := @case_D_iff_not_end_2 SC n1 hn1 J h1.2.1 j1
    rw [hj1,h2] at hnd
    have h3 := Decidable.or_iff_not_not_and_not.mpr hnd
    cases' h3 with h3 h3
    rw [hj1,h3]
    exact Or.inl rfl
    rw [hj1,h3]
    exact Or.inr rfl
    · exact hn1
    · exact h1.2.1
  }
  {
    intro h1
    rw [←or_and_right] at h1
    exact h1.2
  }
  apply Finset.disjoint_filter.mpr
  intro J h1 h2 h3
  apply @zero_ne_last SC n1 hn1
  apply @delete_vertex_inj SC n1 hn1 J h2.2.2.1
  rw [←h2.1,←h3.1]
}


lemma case_C_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h1 : case_C SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 2 := by {
  obtain ⟨k1,q, h1⟩  := h1
  have h2 := @case_AC_ex_unique SC n1 hn1 I hs k1 q h1.2 h1.1.2
  have h3 := @case_BC_ex_unique SC n1 hn1 I hs k1 q h1.2 h1.1.1
  rw [Fintype.existsUnique_iff_card_one] at h2 h3
  rw [case_ABC_count_disj SC I k1 q h1.2,h2,h3]
  exact hn1
}

lemma case_B_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h2 : case_B SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 1 := by {
  obtain ⟨k1, h1⟩  := id h2
  have h4 : Fin.last SC.p ≠ 0 := @p_ne_zero_of_cube SC n1 hn1
  have h3 := @case_BC_ex_unique SC n1 hn1 I hs k1 _ h1 h4
  rw [Fintype.existsUnique_iff_card_one] at h3
  rw [case_ABC_count_disj SC I k1 (Fin.last SC.p) h1, h3]
  simp only [Nat.add_eq_left]
  apply Finset.card_filter_eq_zero_iff.mpr
  intro J h5
  apply case_B_not_last SC I h2
  exact hn1
}

lemma case_A_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h2 : case_A SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 1 := by {
  obtain ⟨k1, h1⟩  := id h2
  have h4 : Fin.last SC.p ≠ 0 := @p_ne_zero_of_cube SC n1 hn1
  have h3 := @case_AC_ex_unique SC n1 hn1 I hs k1 _ h1 h4.symm
  rw [Fintype.existsUnique_iff_card_one] at h3
  rw [case_ABC_count_disj SC I k1 0 h1, h3]
  simp only [Nat.add_eq_right]
  apply Finset.card_filter_eq_zero_iff.mpr
  intro J h5
  apply case_A_not_zero SC I h2
  exact hn1
}

end cases_ABCD

-- used in other file
lemma boundary_is_A_or_B {hn1 : n1 + 1 = SC.n} I (hbf : @is_boundary_face SC n1 I)
    : case_A SC I ∨ case_B SC I := by {
  have hs : simplex SC n1 I := by {
    obtain ⟨J,hJ⟩ := hbf
    exact hJ.1.1
  }
  unfold is_boundary_face at hbf
  rw [Fintype.existsUnique_iff_card_one] at hbf
  have h1 := one_of_ABCD SC I
  rw [←or_assoc] at h1
  cases' h1 with h1 h1
  assumption
  cases' h1 with h1 h1
  rw [@case_C_parent_count SC n1 hn1 I hs h1] at hbf
  simp only [OfNat.ofNat_ne_one] at hbf
  rw [@case_D_parent_count SC n1 hn1 I hs h1] at hbf
  simp only [OfNat.ofNat_ne_one] at hbf
}

-- used in other file
lemma case_B_boundary {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I)
    (h1 : case_B SC I) : is_boundary_face SC I :=
  (Fintype.existsUnique_iff_card_one _).mpr (@case_B_parent_count SC n1 hn1 I hs h1)


-- used in other file
lemma parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) :
    Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} ∈ {c | c = 1 ∨ c = 2} := by {
  simp only [Set.mem_setOf_eq]
  have h1 := one_of_ABCD SC I
  rw [←or_assoc] at h1
  cases' h1 with h1 h1
  left
  cases' h1 with h2 h2
  exact @case_A_parent_count SC n1 hn1 I hs h2
  exact @case_B_parent_count SC n1 hn1 I hs h2
  right
  cases' h1 with h2 h2
  exact @case_C_parent_count SC n1 hn1 I hs h2
  exact @case_D_parent_count SC n1 hn1 I hs h2
}
end

section
-- module Solutions.OAIQ683EF.cubical_sperner
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI


open Classical



section completeness

lemma complete_simplex_iff {SC} m I(hs : simplex SC m I) :
    complete_simplex SC m I ↔ ∀ c, c ≤ m → ∃ i, SC.RL (I i) = c := by {
  apply Iff.intro
  {
    intro h1 c hc
    rwa [← Set.mem_range, h1.2, Set.mem_setOf_eq]
  }
  {
    intro c1
    apply And.intro hs
    refine Set.toFinset_inj.mp ?_
    refine (Finset.eq_iff_card_ge_of_superset ?_).mp ?_
    {
      simp only [Set.toFinset_range, Set.toFinset_subset, Finset.coe_image, Finset.coe_univ,
        Set.image_univ]
      intro c hc
      simp only [Set.mem_range, c1 c hc]
    }
    let f1 := fun (j : ℕ ) ↦ SC.RL (I (Fin.ofNat _ j))
    apply Finset.card_le_card_of_surjOn f1
    intro j h1
    simp only [Set.toFinset_range, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_range] at h1
    obtain ⟨ i, hi⟩ := h1
    use i
    simp only [Set.coe_toFinset, Set.mem_setOf_eq]
    apply And.intro (Fin.is_le i)
    unfold f1
    rw [← hi]
    simp only [Fin.ofNat_eq_cast, Fin.cast_val_eq_self]
  }
}


lemma rl_inj_of_complete {SC} m I (hcs : complete_simplex SC m I):
    ∀ i1 i2, SC.RL (I i1) = SC.RL (I i2) → i1 = i2 := by {
  let f1 : Fin (m+1) → Fin (m+1) := fun j ↦ Fin.ofNat _ (SC.RL (I j))
  suffices h1 : Function.Injective f1 by {
    intro i1 i2 h2
    apply h1
    unfold f1
    rw [h2]
  }
  have h2 := hcs.2
  apply Function.Surjective.injective_of_finite
  rfl
  rw [complete_simplex_iff _ _ hcs.1] at hcs
  intro c
  obtain ⟨a, ha⟩ := hcs c (Fin.is_le c)
  use a
  unfold f1
  rw [ha]
  exact Fin.cast_val_eq_self c
}


lemma char_complete_face {SC n1 hn1} I J (hs : simplex SC SC.n J) :
    complete_simplex SC n1 I ∧ is_face SC I J
    ↔ ∃ i, I = @delete_vertex SC n1 hn1 i J
    ∧ ∀ (c:ℕ ), c ≤ n1 → ∃ i2, i2 ≠ i ∧ SC.RL (J i2) = c := by {
  apply Iff.intro
  {
    rw [child_simplex_char]
    intro h1
    obtain ⟨i, hi1 ⟩ := h1.2
    use i
    apply And.intro hi1
    intro c hc
    have h2 := (complete_simplex_iff n1 I h1.1.1).mp h1.1 c hc
    obtain ⟨j, hj⟩ := h2
    rw [← hj, hi1]
    unfold delete_vertex
    use @insert_index SC n1 hn1 i j
    apply And.intro _ rfl
    apply insert_index_ne
    exact hn1
    exact hs
  }
  {
    intro h1
    obtain ⟨i, hi1 ⟩ := h1
    have hface : is_face SC I J := by {
      rw [child_simplex_char]
      use i
      exact hi1.1
      exact hs
    }
    apply And.intro _ hface
    rw [complete_simplex_iff n1 I hface.1]
    intro c hc
    obtain ⟨i2, hi2⟩ := hi1.2 c hc
    have h3 := @almost_surjective_of_insert_index SC n1 hn1 i i2 hi2.1
    obtain ⟨j, hj⟩ := h3
    use j
    rw [hi1.1, ← hi2.2, hj]
    rfl
  }
}


lemma complete_child_uniq {SC n1} {hn1 : n1 + 1 = SC.n} J (hcs : complete_simplex SC SC.n J) :
    ∃! (I : Fin (n1+1) → SC.G), complete_simplex SC n1 I ∧ is_face SC I J := by {
  have h4 : ∃ i, SC.RL (J i) = SC.n := by {
    rw [← Set.mem_range, hcs.2]
    simp only [Set.mem_setOf_eq, le_refl]
  }
  obtain ⟨ i, hi⟩ := h4
  let I := @delete_vertex SC n1 hn1 i J
  have hs2 : simplex SC n1 I := by {
    apply delete_vertex_simplex
    exact hcs.1
  }
  use I
  have h1 : complete_simplex SC n1 I ∧ is_face SC I J := by
  {
    rw [@char_complete_face SC n1 hn1 _ _ hcs.1]
    use i
    apply And.intro rfl
    rw [complete_simplex_iff] at hcs
    {
      intro c hc
      have h3 : c ≤ SC.n := by omega
      obtain ⟨i2, hi2 ⟩ := hcs c h3
      use i2
      apply And.intro _ hi2
      intro h4
      rw [h4, hi, ← hn1] at hi2
      rw [← hi2] at hc
      revert hc
      simp only [add_le_iff_nonpos_right, nonpos_iff_eq_zero, one_ne_zero, imp_self]
    }
    {
      exact hcs.1
    }
  }
  simp only
  apply And.intro h1
  intro I2 h2
  rw [@char_complete_face SC n1 hn1 _ _ hcs.1] at h2
  obtain ⟨ i2, hi2 ⟩ := h2
  have h2 : SC.RL (J i2) = SC.n := by {
    let c2 := SC.RL (J i2)
    suffices h3 : ¬ (c2 ≤ n1) by {
      apply le_antisymm (SC.rl_proper (J i2)).1
      omega
    }
    intro h2
    obtain ⟨i3, hi3⟩ := hi2.2 c2 h2
    apply hi3.1
    apply rl_inj_of_complete SC.n J hcs
    exact hi3.2
  }
  suffices h3 : i2 = i by {
    rw [hi2.1, h3]
  }
  apply rl_inj_of_complete SC.n J hcs
  rw [h2]
  exact (Eq.symm hi)
}


lemma incomplete_childs {SC n1} {hn1 : n1 + 1 = SC.n} J (hs : simplex SC SC.n J)
    (hnc : ¬ complete_simplex SC SC.n J):
    Even (Finset.card { I : Fin (n1 + 1) → SC.G | complete_simplex SC n1 I ∧ is_face SC I J}) := by {
  let S : Finset _:= { I : Fin (n1 + 1) → SC.G | complete_simplex SC n1 I ∧ is_face SC I J}
  let c := S.card
  suffices h1 : c > 0 → c = 2 by {
    suffices h2 : Even c by {exact h2}
    by_cases h3 : c > 0
    rw [h1 h3]
    exact even_two
    use 0
    omega
  }
  intro cpos
  have h1 : Finset.Nonempty S := by {
    apply Finset.card_ne_zero.mp
    omega
  }
  obtain ⟨I1, h1 ⟩ := h1
  have hI1S := h1
  unfold S at h1
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1
  obtain ⟨i1, hi1 ⟩ := (@char_complete_face SC n1 hn1 I1 J hs).mp h1
  apply Finset.card_eq_two.mpr
  have h2 : SC.RL (J i1) ≤ n1 := by {
    by_contra h3
    apply hnc
    rw [complete_simplex_iff _ _ hs]
    intro c hc
    by_cases h4 : c ≤ n1
    {
      obtain ⟨i2, hi2 ⟩ := hi1.2 c h4
      use i2
      exact hi2.2
    }
    {
      use i1
      have h6 : c = SC.n := le_antisymm hc (le_of_eq_of_le hn1.symm (not_le.mp h4))
      rw [h6]
      apply le_antisymm (SC.rl_proper (J i1)).1
      exact le_of_eq_of_le hn1.symm (not_le.mp h3)
    }
  }
  obtain ⟨i2, hi2⟩ := hi1.2 (SC.RL (J i1)) h2
  let I2 := @delete_vertex SC n1 hn1 i2 J
  have hI2S : I2 ∈ S := by {
    unfold S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [@char_complete_face SC n1 hn1 I2 J hs]
    use i2
    apply And.intro rfl
    intro c hc
    obtain ⟨i3, hi3⟩ := hi1.2 c hc
    by_cases h4 : i3 = i2
    {
      use i1
      rw [← hi3.2,h4, hi2.2]
      exact And.intro hi2.1.symm rfl
    }
    {
      use i3
      exact And.imp_left (fun a ↦ h4) hi3
    }
  }
  use I1, I2
  apply And.intro
  {
    intro h3
    apply hi2.1
    apply @delete_vertex_inj SC n1 hn1 J hs
    rw [← hi1.1, h3]
  }
  ext I3
  simp only [Finset.mem_insert, Finset.mem_singleton]
  apply Iff.intro
  {
    intro h3
    unfold S at h3
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h3
    have h31 := h3
    rw [@char_complete_face SC n1 hn1 I3 J hs] at h3
    obtain ⟨ i3, hi3 ⟩ := h3
    by_contra h4
    simp only [not_or] at h4
    rw [hi1.1] at h4
    have h7 : ∀ i4, ¬ (I3 = @delete_vertex SC n1 hn1 i4 J) → i4 ≠ i3 := by {
      intro i4 h8 h9
      apply h8
      rw [hi3.1, h9]
    }
    have h5 := @almost_surjective_of_insert_index SC n1 hn1 i3
    obtain ⟨ k1, hk1 ⟩ := h5 i1 (h7 i1 h4.1)
    obtain ⟨ k2, hk2 ⟩ := h5 i2 (h7 i2 h4.2)
    apply hi2.1
    suffices h7 : k1 = k2 by {
      rw [hk1, hk2, h7]
    }
    apply rl_inj_of_complete n1 I3 h31.1
    rw [hi3.1]
    unfold delete_vertex
    rw [← hk1, ← hk2]
    exact hi2.2.symm
  }
  {
    intro h5
    cases h5
    rename_i h9
    rwa [h9]
    rename_i h9
    rwa [h9]
  }
}


lemma complete_boundary_face_last {SC n1} {hn1 : n1 + 1 = SC.n} (I : Fin (n1 + 1) → SC.G)
    (hcbf : complete_boundary_face SC I) :
    ∀ i, ∀ j, j.1 + 1 = SC.n →  (I i j).1 = SC.p := by {
  intro i j hj
  revert i
  have h3 := @boundary_is_A_or_B SC n1 hn1 I hcbf.1
  have h1 : j.1 = n1 := by omega
  have h4 : ∀ n2, n2 ≤ n1 → ∃ i, SC.RL (I i) = n2 := by {
    intro n2 hn2
    rw [← Set.mem_range, hcbf.2.2]
    simp only [Set.mem_setOf_eq, hn2]
  }
  have h6 (j2 : Fin SC.n) : j2.1 ≤ n1 := by omega
  cases h3
  {
    rename_i h1
    obtain ⟨ j2, hj2⟩ := h1
    exfalso
    obtain ⟨i, hi⟩ := h4 j2.1 (h6 j2)
    have h5 := ((SC.rl_proper (I i)).2 j2).1 (hj2 i)
    exact h5 hi
  }
  {
    rename_i h1
    obtain ⟨ j2, hj2⟩ := h1
    have hj3 i : (I i j2).1 = SC.p := by {
      rw [hj2 i]
      exact Fin.val_last SC.p
    }
    suffices h3 : j = j2 by {
      intro i
      rw [h3, hj3 i]
    }
    have h3 := SC.rl_proper
    obtain ⟨i, hi⟩ := h4 n1 (Nat.le_refl n1)
    have h5 := ((SC.rl_proper (I i)).2 j2).2 (hj3 i)
    rw [hi] at h5
    ext
    rw [h1]
    exact Nat.le_antisymm h5 (h6 j2)
  }
}

end completeness



section handshake

variable {A B : Type*}
variable [Fintype A] [Fintype B]

lemma handshake_3 (r : A → B → Prop) (c : A → Prop)
    (h1 : ∀ a, c a ↔ Odd (Finset.card {b | r a b}))
    : Odd (Finset.card {a | c a}) ↔ Odd (∑ a, Finset.card {b | r a b}) := by {
  rw [Finset.odd_sum_iff_odd_card_odd]
  rw [iff_eq_eq]
  congr
  ext a
  exact h1 a
}

lemma handshake_2 (r : A → B → Prop)
    (c : A → Prop) (d : B → Prop)
    (h1 : ∀ a, c a ↔ Odd (Finset.card {b | r a b}))
    (h2 : ∀ b, d b ↔ Odd (Finset.card {a | r a b})) :
    Odd (Finset.card {a | c a}) → Odd (Finset.card {b | d b}) := by {
  intro h3
  have h5 : ∑ a, Finset.card {b | r a b} = ∑ b, Finset.card {a | r a b} := by {
    apply Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
  }
  let r2 b a := r a b
  rw [handshake_3 r2 d h2, ←h5]
  rwa [←handshake_3 r c h1]
}

lemma handshake_1 (r : A → B → Prop)
    (c1 c2 c3: A → Prop) (d1 d2: B → Prop)
    (h1 : ∀ b, d1 b → ∃! a, c2 a ∧ r a b)
    (h2 : ∀ b, d2 b → ¬ d1 b → Even (Finset.card { a | c2 a ∧ r a b}))
    (h3 : ∀ a, c3 a → Finset.card { b | r a b} ∈ {c | c = 1 ∨ c = 2})
    (h5 : ∀ a, c1 a ↔ (∃! b, r a b) ∧ c2 a)
    (h6 : ∀ a, c2 a → c3 a) (h7 : ∀ b, ∀ a, r a b → d2 b)
    : Odd (Finset.card {a : A | c1 a}) → Odd (Finset.card {b : B | d1 b}) := by {
  let r2 a b := c2 a ∧ r a b
  apply handshake_2 r2
  {
    intro a
    rw [h5]
    by_cases p1 : c2 a
    unfold r2
    simp only [p1, and_true, true_and]
    rw [Fintype.existsUnique_iff_card_one]
    apply Iff.intro
    {
      intro p2
      use 0
      rwa [mul_zero, zero_add]
    }
    {
      intro p2
      have p3 := h3 a (h6 a p1)
      simp only [Set.mem_setOf_eq] at p3
      cases p3
      rename_i p4
      exact p4
      rename_i p4
      rw [p4] at p2
      exfalso
      revert p2
      simp only [imp_false, Nat.not_odd_iff_even, even_two]
    }
    {
      unfold r2
      simp only [p1, and_false, false_and, Finset.filter_false, Finset.card_empty, Nat.not_odd_zero]
    }
  }
  {
    intro b
    by_cases p1 : d1 b
    {
      simp only [p1, true_iff]
      use 0
      rw [mul_zero, zero_add]
      rw [← Fintype.existsUnique_iff_card_one]
      exact h1 b p1
    }
    {
      simp only [p1, false_iff]
      intro p2
      have p5 : Finset.Nonempty {a | r2 a b} := by {
        have p3 : Odd (Finset.card { a | r2 a b}) := by {
          convert p2
        }
        apply Finset.card_ne_zero.mp
        intro p4
        revert p3
        rw [p4]
        simp only [Nat.not_odd_zero, imp_self]
      }
      have p3 : d2 b := by {
        obtain ⟨a, p6⟩ := p5
        apply h7 b a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at p6
        exact p6.2
      }
      revert p2
      have p4 := h2 b p3 p1
      simp only [imp_false, Nat.not_odd_iff_even]
      convert p4
    }
  }
}

end handshake



lemma odd_of_boundary_faces SC {n1} {hn1 : n1 + 1 = SC.n}:
    Odd (Finset.card { I : Fin (n1 + 1) → SC.G | complete_boundary_face SC I})
    → Odd (Finset.card { I | complete_simplex SC SC.n I}) := by {
  apply handshake_1 (is_face SC)
  apply @complete_child_uniq SC n1 hn1
  apply @incomplete_childs SC n1 hn1
  apply @parent_count SC n1 hn1
  {
    intro I
    rfl
  }
  exact fun _ h1 ↦ h1.1
  exact fun _ _ h1 ↦ h1.2.1
}


section induction_step

variable (SC : SpernerCube)
variable {n1 : ℕ}


lemma child_map_inj {hn1 : n1 + 1 = SC.n }: Function.Injective (@child_map SC n1) := by {
  intro v1 v2 h1
  ext i
  have h0 : NeZero SC.n := by {
    rw [← hn1]
    exact instNeZeroNatHAdd_1
  }
  rw [← child_map_applied SC v1]
  rw [← child_map_applied SC v2]
  rwa [h1]
  exact hn1
}

lemma child_map_surj_on {hn1 : n1 + 1 = SC.n} w
    (h1 : ∀ j, j.1 + 1 = SC.n → w j = SC.p)
    : ∃ v, @child_map SC n1 v = w := by {
  have h0 : NeZero SC.n := by {
    rw [← hn1]
    exact instNeZeroNatHAdd_1
  }
  let v2 : Fin n1 → Fin (SC.p +1) := fun i ↦ w (Fin.ofNat _ i.1)
  use v2
  apply funext
  intro i
  unfold child_map
  cases n1
  {
    simp only
    have h2 := h1 0
    simp only [Fin.val_zero, zero_add] at h2 hn1
    have h3 : i = 0 := by {
      have h4 := i.2
      simp only [← hn1] at h4
      ext
      simp only [Fin.val_zero]
      exact Nat.lt_one_iff.mp h4
    }
    rw [h3]
    exact Fin.eq_of_val_eq (id (Eq.symm (h2 hn1)))
  }
  {
    rename_i n2
    have h2 := h1 i
    by_cases h3 : i.1 +1 = SC.n
    {
      simp only [h3, ↓reduceIte]
      exact Eq.symm (Fin.eq_of_val_eq (h1 i h3))
    }
    simp only [h3, ↓reduceIte, Nat.succ_eq_add_one]
    unfold v2
    congr
    simp only [Fin.ofNat_eq_cast]
    rw [Fin.val_cast_of_lt]
    exact Fin.cast_val_eq_self i
    have h4 := i.2
    simp only [← hn1] at h3 h4
    omega
  }
}


end induction_step


lemma induction_start (SC : SpernerCube) (h0 : 0 = SC.n)
    : Odd (Finset.card { I | complete_simplex SC SC.n I}) := by {
  use 0
  simp only [mul_zero, zero_add]
  rw [←Fintype.existsUnique_iff_card_one]
  let b : SC.G := fun _ ↦ 0
  let a : Fin (SC.n + 1) → SC.G := fun _ ↦ b
  use a
  simp only
  have h1 (x : Fin (SC.n+1)) : x = 0 := by {
    ext
    simp only [Fin.val_zero]
    rw [← Nat.lt_one_iff]
    apply Fin.val_lt_of_le x
    rw [←h0]
  }
  have hf (j : Fin SC.n) : False := by {
    apply Fin.elim0
    rwa [h0]
  }
  apply And.intro
  apply And.intro
  apply And.intro
  {
    intro x1 x2 _
    rw [h1 x1, h1 x2]
  }
  {
    intro i hi j
    exact False.elim ( hf j )
  }
  {
    ext i
    simp only [← h0]
    simp only [Set.mem_range, nonpos_iff_eq_zero, Set.setOf_eq_eq_singleton, Set.mem_singleton_iff]
    have h3 : ∀ c, SC.RL (a c) = 0 := by {
      intro c
      have h2 := (SC.rl_proper (a c)).1
      simp only [← h0] at h2
      omega
    }
    apply Iff.intro
    {
      intro h2
      cases h2
      rename_i c hc
      rw [h3 c] at hc
      exact (Eq.symm hc)
    }
    {
      intro hi0
      use 0
      rw [hi0]
      exact h3 0
    }
  }
  {
    intro a2 h2
    ext i
    apply funext
    intro j
    exact False.elim ( hf j )
  }
}

theorem strong_cubical_sperner (k: ℕ ) : ∀ (SC : SpernerCube), k = SC.n →
    Odd (Finset.card { I | complete_simplex SC SC.n I}) := by {
  induction' k with k hind
  {
    intro SC hk
    exact induction_start SC hk
  }
  {
    intro SC1 hk1
    apply @odd_of_boundary_faces SC1 k hk1
    let SC2 := @child_cube SC1 k hk1
    have hnz : NeZero SC1.n := by {
      rw [← hk1]
      exact instNeZeroNatHAdd_1
    }
    have h2 := hind SC2 rfl
    apply Eq.mpr _ h2
    apply congrArg
    let f1 : SC2.G → SC1.G := child_map SC1
    let f2 : (Fin (k+1)→ SC2.G) → (Fin (k+1)→ SC1.G) := fun a ↦ fun b ↦ f1 (a b)
    have hf1inj : Function.Injective f1 := by {
      apply child_map_inj SC1
      rw [← hk1]
      rfl
    }
    symm
    have hcomp I : complete_boundary_face SC1 (f2 I) ↔ complete_simplex SC2 SC2.n I := by {
      unfold complete_boundary_face complete_simplex
      have h_last j k: j.1 + 1 = SC1.n → f2 I k j = SC1.p := by {
        apply child_map_last
      }
      have h_bf : simplex SC1 k (f2 I) ↔ is_boundary_face SC1 (f2 I) ∧ simplex SC1 k (f2 I):= by {
        simp only [iff_and_self]
        intro hs
        apply @case_B_boundary SC1 k hk1
        exact hs
        use (Fin.ofNat _ k)
        intro i
        ext
        apply h_last
        simp [← hk1]
      }
      rw [← and_assoc, ←h_bf]
      have h3 : SC2.n = k := rfl
      apply and_congr
      apply and_congr
      {
        apply Iff.intro
        {
          intro h4 i1 i2 h5
          exact h4 (congrArg f1 h5)
        }
        {
          intro h4 i1 i2 h5
          apply h4
          apply hf1inj h5
        }
      }
      {
        simp only [h3]
        apply forall₂_congr
        intro i hi1
        apply Iff.intro
        {
          intro h4 j
          have h6 k : (f2 I k (Fin.ofNat _ j.1)) = (I k j) := by {
            unfold f2
            apply child_map_applied
            rw [← hk1]
            rfl
          }
          rw [← h6, ← h6, ←h6, ← h6]
          exact h4 (Fin.ofNat _ j.1)
        }
        {
          intro h4 j
          by_cases h5 : j.1 + 1 = SC1.n
          {
            rw [h_last, h_last, h_last, h_last]
            simp only [le_refl, le_add_iff_nonneg_right, zero_le,
              and_self]
            repeat' exact h5
          }
          {
            have h7 : j.1 < SC2.n := by {
              rw [h3]
              have h6 := j.2
              simp only [← hk1] at h5 h6
              omega
            }
            have hn02 : NeZero SC2.n := by {
              exact NeZero.of_gt hi1
            }
            let j2 : Fin SC2.n := (Fin.ofNat _ j.1)
            have h8 : j = (Fin.ofNat _ j2.1) := by {
              unfold j2
              simp only [Fin.ofNat_eq_cast,]
              rw [Fin.val_cast_of_lt]
              exact Eq.symm (Fin.cast_val_eq_self j)
              exact h7
            }
            have h6 k : (f2 I k j) = (I k j2) := by {
              unfold f2
              rw [h8]
              apply child_map_applied
              exact hk1
            }
            rw [h6, h6, h6, h6]
            exact h4 j2
          }
        }
      }
      exact Eq.congr_right rfl
    }
    apply Finset.card_nbij f2
    {
      intro I hI
      have hI' : complete_simplex SC2 SC2.n I :=
        (Finset.mem_filter.mp (Finset.mem_coe.mp hI)).2
      exact Finset.mem_coe.mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcomp I).mpr hI'⟩)
    }
    {
      intro I1 h41 I2 h42 h5
      ext i
      apply hf1inj
      exact congrFun h5 i
    }
    {
      simp only [Finset.coe_filter, Finset.mem_univ, true_and]
      intro J
      simp only [Set.mem_setOf_eq, Set.mem_image]
      intro h3
      have h4 : ∃ I, f2 I = J := by {
        suffices h6 : ∀ i, ∃ ii, f1 ii = J i by {
          obtain ⟨I, h5⟩  := axiomOfChoice h6
          use I
          ext i
          exact h5 i
        }
        intro i
        have h5 := @child_map_surj_on SC1 k hk1
        apply h5
        exact @complete_boundary_face_last SC1 k hk1 J h3 i
      }
      obtain ⟨I, h4⟩ := h4
      use I
      simp only [h4, and_true]
      first
        | exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
            ⟨Finset.mem_univ I, (hcomp I).mp (h4 ▸ h3)⟩)
        | exact (hcomp I).mp (h4 ▸ h3)
    }
  }

}

theorem weaker_cubical_sperner SC : ∃ I, complete_simplex SC SC.n I := by {
  have h1 := strong_cubical_sperner SC.n SC rfl
  obtain ⟨k1, hk1⟩ := h1
  have h2 : 0 < 2 * k1 + 1 := by omega
  rw [←hk1, Finset.card_pos] at h2
  obtain ⟨I, hI1⟩ := h2
  use I
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI1
  exact hI1
}
end

section
-- module Solutions.OAIQ683EF.apply_cubical_sperner
attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.deckAction _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

open Classical

/-
shows the fixed-point theorem for the unit cube
by applying the cubical sperner's lemma
-/


variable {n : ℕ}

lemma reduced_label_props_3 (f : @unit_cube n → @unit_cube n) (x : @unit_cube n) (k : Fin n)
    : (@rl_point n f x = k → (f x).1 k ≤ x.1 k) ∧ (@rl_point n f x > k → (f x).1 k ≥ x.1 k) := by {
  have h1 := (reduced_label_props_1 f x).2 k
  apply And.intro
  {
    intro h2
    cases h1.1 h2
    (expose_names; exact le_of_lt h)
    rename_i h3
    rw [h3]
    exact (f x).2.2 k
  }
  {
    contrapose!
    intro h2
    apply h1.2
    exact Or.inl h2
  }
}

lemma dist_discrete_map p (ppos: 0 < p) (v1 v2 : Fin n → Fin (p+1))
    (h1 : ∀ k, (v1 k).1 ≤ (v2 k).1 + 1 ∧ (v2 k).1 ≤ (v1 k).1 + 1) :
    dist (discrete_map p v1) (discrete_map p v2) ≤ 1 / p := by {
  let x1 := (discrete_map p v1).1
  let x2 := (discrete_map p v2).1
  show dist x1 x2 ≤ 1 / p
  refine (dist_pi_le_iff ?_).mpr ?_
  simp only [one_div, inv_nonneg, Nat.cast_nonneg]
  intro k
  have hx1 : x1 k = (v1 k).1 / p := by {rfl}
  have hx2 : x2 k = (v2 k).1 / p := by {rfl}
  rw [hx1, hx2]
  rw [Real.dist_eq, abs_sub_le_iff]
  have h1k := (h1 k).1
  have h2k := (h1 k).2
  apply And.intro
  repeat {
    rw [sub_le_iff_le_add', ← add_div]
    have ppos2 : 0 < (p : ℝ) := Nat.cast_pos'.mpr ppos
    rwa [div_le_div_iff_of_pos_right ppos2, ←Nat.cast_add_one, Nat.cast_le]
  }
}

lemma nearby_points (f : @unit_cube n → @unit_cube n) (p0:ℕ):
    ∃ x0 : @unit_cube n, ∀ k, (f x0).1 k ≥ x0.1 k ∧
    ∃ xk : @unit_cube n, dist x0 xk ≤ 1 / ↑(p0 +1) ∧ (f xk).1 k ≤ xk.1 k := by {
  let p := p0 + 1
  have ppos : 0 < p := by omega
  let SC := @sperner_cube_of_function n f p ppos
  obtain ⟨I, h3⟩ := weaker_cubical_sperner SC
  have h4 j : j ≤ n → ∃ i, SC.RL (I i) = j := by {
    intro h4
    exact h3.2.symm.subset h4
  }
  obtain ⟨i0, hi0⟩ := h4 n (Nat.le_refl n)
  let x0 := discrete_map SC.p (I i0)
  use x0
  intro k
  apply And.intro
  {
    apply (reduced_label_props_3 f x0 k).2
    have h6 : @rl_point _ f x0 = n := by exact hi0
    rw [h6]
    simp only [gt_iff_lt, Fin.is_lt]
  }
  obtain ⟨ik, hik⟩ := h4 k.1 k.is_le'
  let xk := discrete_map SC.p (I ik)
  use xk
  apply And.intro _ $ (reduced_label_props_3 f xk k).1 hik
  unfold x0 xk
  apply dist_discrete_map p ppos
  have h5 := le_add_one_of_simplex SC I h3.1
  intro k
  exact ⟨h5 i0 ik k, h5 ik i0 k⟩
}


theorem fixed_point_unit_cube (f : C(@unit_cube n, @unit_cube n)) : ∃ x, f x = x := by {
  obtain ⟨x0s, hx0⟩ := axiomOfChoice (nearby_points f)
  have hc1 : ∃ xx : @unit_cube n, ∃ (φ:ℕ → ℕ ), StrictMono φ ∧
      Filter.Tendsto (x0s ∘ φ ) Filter.atTop (nhds xx) := by {
    have hc1 : IsCompact (@unit_cube n) := isCompact_Icc
    let x0 : ℕ → Fin n → ℝ := fun i ↦ (x0s i).1
    have h2 : ∀ i, x0 i ∈ unit_cube := fun i ↦ (x0s i).2
    obtain ⟨a, ⟨ha, ⟨φ,h3⟩ ⟩ ⟩ := hc1.isSeqCompact h2
    use ⟨a, ha⟩
    use φ
    exact And.intro h3.1 $ tendsto_subtype_rng.mpr h3.2
  }
  obtain ⟨xxx, ⟨φ, h2⟩ ⟩ := hc1
  let y0 := x0s ∘ φ
  let g : Fin n → @unit_cube n → ℝ := fun k x ↦ x.1 k
  have hc2 k : Continuous (g k) := by {
    exact (continuous_apply k).comp continuous_subtype_val
  }
  have h3 k : xxx.1 k ≤ (f xxx).1 k := by {
    show g k xxx ≤ g k (f xxx)
    have h6 :=  (hc2 k).seqContinuous h2.2
    have h7 := (hc2 k).seqContinuous $ f.2.seqContinuous h2.2
    apply le_of_tendsto_of_tendsto' h6 h7
    exact fun i ↦ (hx0 (φ i) k).1
  }
  have h4 k : (f xxx).1 k ≤ xxx.1 k := by {
    show g k (f xxx) ≤ g k xxx
    have h5 n:= (hx0 (φ n) k).2
    obtain ⟨yk, h6⟩ := axiomOfChoice h5
    have h4 : Filter.Tendsto yk Filter.atTop (nhds xxx) := by {
      apply tendsto_of_tendsto_of_dist h2.2
      have h7 := @tendsto_one_div_add_atTop_nhds_zero_nat ℝ _ _ _ _
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h7 _
      {
        intro i
        apply le_trans (h6 i).1
        simp only [Nat.cast_add, Nat.cast_one, one_div]
        apply inv_anti₀ (Nat.cast_add_one_pos i)
        simp only [add_le_add_iff_right, Nat.cast_le, h2.1.le_apply]
      }
      exact fun _ ↦ dist_nonneg
    }
    have h7 := (hc2 k).seqContinuous h4
    have h8 := (hc2 k).seqContinuous $ f.2.seqContinuous h4
    apply le_of_tendsto_of_tendsto' h8 h7
    exact fun i ↦ (h6 i).2
  }
  use xxx
  ext k
  apply le_antisymm (h4 k) (h3 k)
}
end

section
-- module Solutions.OAIQ683EF.convex_homeos
attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.deckAction _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.totalSpace_t2 _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.componentDarts_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI


/-
some helper lemmas involving homeomorphisms.
-/


lemma homeo_unit_ball {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (s: Set V) (hcvx : Convex ℝ s) (hcmpct : IsCompact s)
    (hni : (interior s).Nonempty):
    Nonempty (s ≃ₜ Metric.closedBall (0: V) 1) := by {
  have h1 := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hcvx hni
  have h2 : Bornology.IsBounded s := IsCompact.isBounded hcmpct
  cases (h1 h2)
  rename_i e he
  have h4 := closure_eq_iff_isClosed.mpr (IsCompact.isClosed hcmpct)
  have e2 := Homeomorph.image e s
  rw [h4] at he
  rw [he.2.1] at e2
  exact Nonempty.intro e2
}


theorem homeo_of_finrank_eq {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (hreq : Module.finrank ℝ V = Module.finrank ℝ W) :
    Nonempty (Metric.closedBall (0: V) 1 ≃ₜ Metric.closedBall (0: W) 1) := by {
  have L := ContinuousLinearEquiv.ofFinrankEq hreq
  let pL := L ⁻¹' (Metric.closedBall (0:W) 1)
  have hpL : pL = L.toHomeomorph ⁻¹' (Metric.closedBall (0:W) 1) := rfl
  have h4 : Convex ℝ pL := Convex.linear_preimage (convex_closedBall 0 1) L.toLinearMap
  have h5 : IsCompact pL := by {
    rw [hpL,Homeomorph.isCompact_preimage]
    exact isCompact_closedBall 0 1
  }
  have h6 : (interior pL).Nonempty := by {
    rw [hpL, ← Homeomorph.preimage_interior]
    refine (Function.Surjective.nonempty_preimage ?_).mpr ?_
    exact Homeomorph.surjective L.toHomeomorph
    use 0
    rw [interior_closedBall]
    {simp only [Metric.mem_ball, dist_self, zero_lt_one]}
    {exact Ne.symm (zero_ne_one' ℝ)}
  }
  have e1 : pL ≃ₜ Metric.closedBall (0:W) 1 := by {
    rw [hpL]
    exact L.toHomeomorph.sets hpL
  }
  have h7 := homeo_unit_ball _ h4 h5 h6
  cases h7
  rename_i e2
  apply Nonempty.intro
  exact e2.symm.trans e1
}


lemma unit_cube_homeo_unit_ball {n}
    : Nonempty (Set.Icc (0 : Fin n → ℝ) 1 ≃ₜ Metric.closedBall (0 : Fin n → ℝ) 1 ) := by
  apply homeo_unit_ball _ (convex_Icc 0 1) isCompact_Icc
  have h1 : Set.Icc (0 : Fin n → ℝ) 1 = Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1) := by
    ext x; simp [Set.mem_Icc, Pi.le_def]
  rw [h1, interior_pi_set Set.finite_univ]
  exact Set.univ_pi_nonempty_iff.mpr fun _ => by
    rw [interior_Icc]; exact ⟨1/2, by norm_num, by norm_num⟩

lemma homeo_unit_cube_of_convex_compact {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (s: Set V) (hcvx : Convex ℝ s) (hcmpct : IsCompact s) (hne : s.Nonempty)
    : ∃ k, Nonempty (s ≃ₜ Set.Icc (0 : Fin k → ℝ) 1) := by {
  haveI := hne.coe_sort
  let W := affineSpan ℝ s
  obtain ⟨ps, hps⟩ := hne
  let pss : W := ⟨ps, mem_affineSpan ℝ hps⟩
  let g2 := AffineIsometryEquiv.constVSub ℝ pss
  let g1 : W → V := fun x ↦ x.1
  let s2 := g1 ⁻¹' s
  let s3 := g2.symm ⁻¹' s2
  have h32 : Convex ℝ s3 := by {
    exact hcvx.affine_preimage
      ((affineSpan ℝ s).subtype.comp
      (AffineIsometryEquiv.constVSub ℝ pss).symm.toAffineMap)
  }
  have h34 : (interior s3).Nonempty := by {
    refine (Convex.interior_nonempty_iff_affineSpan_eq_top h32).mpr ?_
    unfold s3
    rw [←AffineIsometryEquiv.coe_toAffineEquiv]
    rw [← AffineSubspace.comap_span]
    rw [affineSpan_coe_preimage_eq_top]
    rfl
  }
  let g3 := g1.comp g2.symm
  have h4 : Topology.IsEmbedding g3 := by {
    apply Topology.IsEmbedding.subtypeVal.comp g2.symm.toHomeomorph.isEmbedding
  }
  have h5 : Set.MapsTo g3 s3 s := by {
    intro w h1
    unfold s3 s2 at h1
    rwa [Set.mem_preimage, Set.mem_preimage] at h1
  }
  have h6 : Function.Surjective (Set.MapsTo.restrict g3 s3 s h5) := by {
    refine (Set.MapsTo.restrict_surjective_iff h5).mpr ?_
    refine Set.SurjOn.comp_right ?_ ?_
    exact AffineIsometryEquiv.surjective g2.symm
    intro v h1
    refine (Set.mem_image g1 (g1 ⁻¹' s) v).mpr ?_
    have h11 : v ∈ affineSpan ℝ s := mem_affineSpan ℝ h1
    use ⟨v, h11⟩
    simp only [Set.mem_preimage]
    apply And.intro h1 rfl
  }
  let e1 := (h4.restrict h5).toHomeomorphOfSurjective h6
  have h31 : IsCompact s3 := by {
    have h51 : _ → IsCompact Set.univ := (Homeomorph.isCompact_image e1).mp
    simp only [Set.image_univ, EquivLike.range_eq_univ] at h51
    apply isCompact_iff_isCompact_univ.mpr
    apply h51 $ isCompact_iff_isCompact_univ.mp hcmpct
  }
  obtain ⟨e2⟩ := homeo_unit_ball s3 h32 h31 h34
  let k := Module.finrank ℝ W.direction
  obtain ⟨e3⟩ := @unit_cube_homeo_unit_ball k
  have h2 : k = Module.finrank ℝ (Fin k → ℝ) := (Module.finrank_fin_fun ℝ).symm
  obtain ⟨e4⟩ := homeo_of_finrank_eq h2
  let e5 := (e1.symm.trans e2).trans (e4.trans e3.symm)
  use k
  exact Nonempty.intro e5
}
end

section
-- module Solutions.OAIQ683EF.brouwer
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI



/- Brouwer fixed-point theorem:
Every continuous function mapping a nonempty compact convex set to itself has a fixed point
(the set should be a subset of a finite dimensional vector space).

https://en.wikipedia.org/wiki/Brouwer_fixed-point_theorem
-/


theorem brouwer_fixed_point {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    : ∀ (s : Set V), Convex ℝ s → IsCompact s → Set.Nonempty s →
    ∀ (f : C(s, s)), ∃ x, f x = x := by {
  intro s hcvx hcmpct hne f
  obtain ⟨k, ⟨e⟩ ⟩ := homeo_unit_cube_of_convex_compact s hcvx hcmpct hne
  let g := (toContinuousMap e).comp (f.comp (toContinuousMap e.symm))
  obtain ⟨y, hy⟩ := @fixed_point_unit_cube k g
  use (toContinuousMap e.symm) y
  have h1 : e.symm (e (f (e.symm y))) = e.symm y := congrArg e.symm hy
  rwa [e.symm_apply_apply] at h1
}
end

section
-- module Solutions.OAIQ683EF.MatrixMultiplication_AuxiliarySeparation_Convex_FixedPoint
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.totalSpace_t2 _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Fixed points of continuous maps on compact convex sets of real-valued functions. -/

namespace MatrixMultiplication.AuxiliarySeparation

open Set
open scoped BigOperators

private theorem weightSimplex_convex (J : Type*) [Fintype J] :
    Convex ℝ (weightSimplex J) := by
  intro x hx y hy a b ha hb hab
  constructor
  · intro j
    exact add_nonneg (mul_nonneg ha (hx.1 j)) (mul_nonneg hb (hy.1 j))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx.2, hy.2]
    simpa using hab

private theorem weightSimplex_compact (J : Type*) [Fintype J] :
    IsCompact (weightSimplex J) := by
  have hc : IsClosed (weightSimplex J) := by
    change IsClosed ({w : J → ℝ | ∀ j, 0 ≤ w j} ∩ {w | ∑ j, w j = 1})
    have hn : IsClosed {w : J → ℝ | ∀ j, 0 ≤ w j} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun j => isClosed_le continuous_const
        (continuous_apply j : Continuous (fun w : J → ℝ => w j))
    exact hn.inter
      (isClosed_eq (continuous_finsetSum _ fun _ _ => continuous_apply _) continuous_const)
  apply isCompact_Icc.of_isClosed_subset hc
  intro w hw
  constructor
  · exact hw.1
  · intro j
    calc
      w j ≤ ∑ k, w k := Finset.single_le_sum (fun k _ => hw.1 k) (Finset.mem_univ j)
      _ = 1 := hw.2

/-- A finite continuous system of barycentric weights gives an approximate fixed point.
The approximation is measured on any prescribed finite set of coordinates. -/
theorem exists_approximate_fixedPoint_of_weights
    {I J : Type*} [Fintype J] [Nonempty J]
    {K : Set (I → ℝ)} (hK : Convex ℝ K) (f : C(K, K))
    (a : J → K) (w : J → C(K, ℝ))
    (hw0 : ∀ j x, 0 ≤ w j x) (hw1 : ∀ x, ∑ j, w j x = 1)
    (s : Finset I) (ε : ℝ)
    (hclose : ∀ x j, w j x ≠ 0 → ∀ i ∈ s, |(a j).val i - x.val i| ≤ ε) :
    ∃ x : K, ∀ i ∈ s, |(f x).val i - x.val i| ≤ ε := by
  classical
  let D := weightSimplex J
  let b : D → K := fun v =>
    ⟨∑ j, v.val j • (a j).val,
      hK.sum_mem (fun j _ => v.property.1 j) v.property.2 (fun j _ => (a j).property)⟩
  have hb : Continuous b := by
    apply Continuous.subtype_mk
    exact continuous_finsetSum _ fun j _ =>
      ((continuous_apply j).comp continuous_subtype_val).smul continuous_const
  let q : K → D := fun x => ⟨fun j => w j x, (fun j => hw0 j x), hw1 x⟩
  have hq : Continuous q := by
    exact (continuous_pi fun j => (w j).continuous).subtype_mk _
  let g : C(D, D) := ⟨fun v => q (f (b v)), hq.comp (f.continuous.comp hb)⟩
  have hDne : D.Nonempty := by
    let j₀ : J := Classical.choice inferInstance
    refine ⟨Pi.single j₀ 1, ?_, ?_⟩
    · intro j
      by_cases h : j = j₀ <;> simp [h]
    · simp
  obtain ⟨v, hv⟩ := brouwer_fixed_point D (weightSimplex_convex J)
    (weightSimplex_compact J) hDne g
  let x := b v
  have hwv (j : J) : w j (f x) = v.val j := congrArg (fun t : D => t.val j) hv
  refine ⟨x, fun i hi => ?_⟩
  have hx : x.val i - (f x).val i = ∑ j, v.val j * ((a j).val i - (f x).val i) := by
    change (∑ j, v.val j • (a j).val) i - (f x).val i = _
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, v.property.2, one_mul]
  rw [abs_sub_comm, hx]
  calc
    |∑ j, v.val j * ((a j).val i - (f x).val i)|
        ≤ ∑ j, |v.val j * ((a j).val i - (f x).val i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, v.val j * |(a j).val i - (f x).val i| := by
      apply Finset.sum_congr rfl
      intro j _
      rw [abs_mul, abs_of_nonneg (v.property.1 j)]
    _ ≤ ∑ j, v.val j * ε := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : v.val j = 0
      · simp [hj]
      · exact mul_le_mul_of_nonneg_left
          (hclose (f x) j (by rwa [hwv]) i hi) (v.property.1 j)
    _ = ε := by rw [← Finset.sum_mul, v.property.2, one_mul]

theorem exists_finite_partition_weights {I : Type*} {K : Set (I → ℝ)}
    (hK : IsCompact K) (s : Finset I) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∃ a : Fin n → K, ∃ w : Fin n → C(K, ℝ),
      (∀ x j, 0 ≤ w j x) ∧ (∀ x, ∑ j, w j x = 1) ∧
      (∀ x j, w j x ≠ 0 → ∀ i ∈ s, |(a j).val i - x.val i| < ε) := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let U : K → Set K := fun a => {x | ∀ i ∈ s, |a.val i - x.val i| < ε}
  have hUo : ∀ a, IsOpen (U a) := by
    intro a
    have hUa : U a = ⋂ i ∈ s, {x : K | |a.val i - x.val i| < ε} := by
      ext x
      simp [U]
    rw [hUa]
    apply isOpen_biInter_finset
    intro i hi
    exact isOpen_lt (continuous_const.sub ((continuous_apply i).comp continuous_subtype_val)).abs continuous_const
  have hUc : (univ : Set K) ⊆ ⋃ a, U a := by
    intro x hx
    refine mem_iUnion.mpr ⟨x, ?_⟩
    intro i hi
    simpa using hε
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUo hUc
  have htc : (univ : Set K) ⊆ ⋃ a : t, U a.val := by
    intro x hx
    obtain ⟨a, ha⟩ := mem_iUnion.mp (ht hx)
    obtain ⟨hat, hax⟩ := mem_iUnion.mp ha
    exact mem_iUnion.mpr ⟨⟨a, hat⟩, hax⟩
  obtain ⟨w, hw⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun a : t => U a.val) (fun a => hUo a.val) htc
  let e : Fin (Fintype.card t) ≃ t := (Fintype.equivFin t).symm
  refine ⟨Fintype.card t, (fun j => (e j).val), (fun j => w (e j)), ?_, ?_, ?_⟩
  · intro x j
    exact w.nonneg (e j) x
  · intro x
    change ∑ j, w (e j) x = 1
    calc
      ∑ j, w (e j) x = ∑ a : t, w a x := e.sum_comp (fun a => w a x)
      _ = 1 := by simpa only [finsum_eq_sum_of_fintype] using w.sum_eq_one (mem_univ x)
  · intro x j hj i hi
    exact hw (e j) (subset_closure hj) i hi


theorem exists_finite_partition_weights_nonempty {I : Type*} {K : Set (I → ℝ)}
    (hK : IsCompact K) (hne : K.Nonempty) (s : Finset I) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∃ a : Fin n → K, ∃ w : Fin n → C(K, ℝ),
      (∀ x j, 0 ≤ w j x) ∧ (∀ x, ∑ j, w j x = 1) ∧
      (∀ x j, w j x ≠ 0 → ∀ i ∈ s, |(a j).val i - x.val i| < ε) := by
  obtain ⟨n, a, w, hw0, hw1, hwa⟩ := exists_finite_partition_weights hK s hε
  have hn : 0 < n := by
    by_contra hn
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    obtain ⟨x, hx⟩ := hne
    simpa using hw1 ⟨x, hx⟩
  exact ⟨n, hn, a, w, hw0, hw1, hwa⟩

theorem compact_approx_limit {I : Type*} {K : Set (I → ℝ)}
    (hK : IsCompact K) (_hne : K.Nonempty) (f : K → (I → ℝ)) (hf : Continuous f)
    (happrox : ∀ s : Finset I, ∀ ε : ℝ, 0 < ε →
      ∃ x : K, ∀ i ∈ s, |f x i - x.val i| ≤ ε) :
    ∃ x : K, f x = x.val := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let C : (I × {ε : ℝ // 0 < ε}) → Set K :=
    fun p => {x | |f x p.1 - x.val p.1| ≤ p.2.val}
  have hclosed (p : I × {ε : ℝ // 0 < ε}) : IsClosed (C p) := by
    exact isClosed_le
      (((continuous_apply p.1).comp hf).sub
        ((continuous_apply p.1).comp continuous_subtype_val)).abs continuous_const
  have hfinite (s : Finset (I × {ε : ℝ // 0 < ε})) :
      (⋂ p ∈ s, C p).Nonempty := by
    let es : Finset ℝ := insert 1 (s.image fun p => p.2.val)
    have hes : es.Nonempty := ⟨1, by simp [es]⟩
    have he : 0 < es.min' hes := by
      rw [Finset.lt_min'_iff]
      intro e he
      rcases Finset.mem_insert.mp he with rfl | he
      · norm_num
      · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp he
        exact p.2.property
    obtain ⟨x, hx⟩ := happrox (s.image Prod.fst) (es.min' hes) he
    refine ⟨x, ?_⟩
    simp only [Set.mem_iInter]
    intro p hp
    exact (hx p.1 (Finset.mem_image.mpr ⟨p, hp, rfl⟩)).trans
      (Finset.min'_le es p.2.val (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨p, hp, rfl⟩)))
  obtain ⟨x, hx⟩ := CompactSpace.iInter_nonempty hclosed hfinite
  refine ⟨x, funext fun i => ?_⟩
  have hzero : |f x i - x.val i| ≤ 0 := by
    apply le_of_forall_pos_le_add
    intro ε hε
    simpa only [C, Set.mem_ofPred_eq, zero_add] using
      (Set.mem_iInter.mp hx (i, ⟨ε, hε⟩))
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hzero (abs_nonneg _)))


/-- Schauder--Tychonoff for an arbitrary product of real lines. Compactness of the
set, rather than finite dimensionality of the ambient space, is the hypothesis. -/
theorem compact_convex_fixedPoint {I : Type*} {K : Set (I → ℝ)}
    (hKcompact : IsCompact K) (hKconvex : Convex ℝ K) (hKne : K.Nonempty)
    (f : C(K, K)) : ∃ x : K, f x = x := by
  have happrox : ∀ s : Finset I, ∀ ε : ℝ, 0 < ε →
      ∃ x : K, ∀ i ∈ s, |(f x).val i - x.val i| ≤ ε := by
    intro s ε hε
    obtain ⟨n, hn, a, w, hw0, hw1, hwa⟩ :=
      exists_finite_partition_weights_nonempty hKcompact hKne s hε
    let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact exists_approximate_fixedPoint_of_weights hKconvex f a w
      (fun j x => hw0 x j) hw1 s ε
      (fun x j hj i hi => (hwa x j hj i hi).le)
  obtain ⟨x, hx⟩ := compact_approx_limit hKcompact hKne
    (fun x => (f x).val) (continuous_subtype_val.comp f.continuous) happrox
  exact ⟨x, Subtype.ext hx⟩

/-- An unbundled form of the product-space fixed-point theorem. -/
theorem compact_convex_fixedPoint_of_continuous {I : Type*} {K : Set (I → ℝ)}
    (hKcompact : IsCompact K) (hKconvex : Convex ℝ K) (hKne : K.Nonempty)
    (f : K → K) (hf : Continuous f) : ∃ x : K, f x = x :=
  compact_convex_fixedPoint hKcompact hKconvex hKne ⟨f, hf⟩

end MatrixMultiplication.AuxiliarySeparation

end OAI
end

section
-- module Solutions.OAIQ683EF.MatrixMultiplication_AuxiliarySeparation_Spectrum_Catalyst
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Catalysts from additive completion certificates

Equality in the Grothendieck additive group means equality after adding a
common element of the original semiring. This gives catalytic inequalities
without assuming additive cancellation.
-/

namespace MatrixMultiplication.AuxiliarySeparation

open Algebra

variable {S : Type*} [CommSemiring S] [Preorder S]

/-- A negative-unit certificate in the additive completion gives a catalytic
inequality in the original semiring, even when its addition is not cancellative. -/
theorem exists_catalyst_of_completion_eq
    (hadd : ∀ a b c d : S, a ≤ b → c ≤ d → a + c ≤ b + d)
    (m k : ℕ) (d X Y s : S) (hXY : X ≤ Y)
    (heq : -(m : ℤ) • GrothendieckAddGroup.of (1 : S) =
      GrothendieckAddGroup.of Y - GrothendieckAddGroup.of X +
        GrothendieckAddGroup.of (d * s) - k • GrothendieckAddGroup.of s) :
    ∃ D : S, D + (m : S) + d * s ≤ D + (k : S) * s := by
  let η : S →+ GrothendieckAddGroup S := GrothendieckAddGroup.of
  have hm : η (m : S) = m • η 1 := by
    rw [← nsmul_one m, map_nsmul]
  have hk : η ((k : S) * s) = k • η s := by
    rw [← nsmul_eq_mul, map_nsmul]
  have heq' : η ((m : S) + Y + d * s) = η (X + (k : S) * s) := by
    simp only [map_add, hm, hk]
    change -(m : ℤ) • η 1 = η Y - η X + η (d * s) - k • η s at heq
    simp only [neg_zsmul, natCast_zsmul] at heq
    calc
      m • η 1 + η Y + η (d * s) =
          m • η 1 + (η Y - η X + η (d * s) - k • η s) + η X + k • η s := by abel
      _ = m • η 1 + -(m • η 1) + η X + k • η s := by rw [← heq]
      _ = η X + k • η s := by abel
  obtain ⟨C, hC⟩ := (AddLocalization.addMonoidOf (⊤ : AddSubmonoid S)).exists_of_eq heq'
  refine ⟨(C : S) + Y, ?_⟩
  calc
    ((C : S) + Y) + (m : S) + d * s = (C : S) + ((m : S) + Y + d * s) := by ac_rfl
    _ = (C : S) + (X + (k : S) * s) := hC
    _ ≤ (C : S) + (Y + (k : S) * s) :=
      hadd _ _ _ _ le_rfl (hadd _ _ _ _ hXY le_rfl)
    _ = ((C : S) + Y) + (k : S) * s := by ac_rfl

/-- A finite nonnegative integral combination of completion relations gives
one catalytic inequality. The catalyst absorbs the aggregate of the ordered
relations, and the resulting test element is the same combination of the
original test elements. -/
theorem exists_catalyst_of_completion_sum_eq
    (hadd : ∀ a b c d : S, a ≤ b → c ≤ d → a + c ≤ b + d)
    {I : Type*} [Fintype I] (m k : ℕ) (d : S)
    (n : I → ℕ) (X Y Z : I → S) (hXY : ∀ i, X i ≤ Y i)
    (heq : -(m : ℤ) • GrothendieckAddGroup.of (1 : S) =
      ∑ i, n i • (GrothendieckAddGroup.of (Y i) - GrothendieckAddGroup.of (X i) +
        GrothendieckAddGroup.of (d * Z i) - k • GrothendieckAddGroup.of (Z i))) :
    ∃ D : S, D + (m : S) + d * (∑ i, n i • Z i) ≤
      D + (k : S) * (∑ i, n i • Z i) := by
  classical
  have hnsmul (a b : S) (hab : a ≤ b) (l : ℕ) : l • a ≤ l • b := by
    induction l with
    | zero => simp
    | succ l ih => simpa only [succ_nsmul] using hadd _ _ _ _ ih hab
  have hsum (t : Finset I) : ∑ i ∈ t, n i • X i ≤ ∑ i ∈ t, n i • Y i := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      simpa only [Finset.sum_insert hi] using
        hadd _ _ _ _ (hnsmul (X i) (Y i) (hXY i) (n i)) ih
  apply exists_catalyst_of_completion_eq hadd m k d
    (∑ i, n i • X i) (∑ i, n i • Y i) (∑ i, n i • Z i) (hsum Finset.univ)
  convert heq using 1
  all_goals try with_reducible_and_instances rfl
  simp only [smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    map_sum, map_nsmul, Finset.mul_sum, mul_smul_comm, ← smul_comm k]
  rw [Finset.smul_sum]

end MatrixMultiplication.AuxiliarySeparation

end OAI
end

section
-- module Solutions.OAIQ683EF.MatrixMultiplication_AuxiliarySeparation_Spectrum_Coordinates
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Extending a finite coordinate functional

A linear functional on a finite coordinate set determines a state on the
whole index type by evaluating coordinate indicators. Its value on any
finitely supported integral vector depends only on those finite coordinates.
-/

noncomputable section

namespace MatrixMultiplication.AuxiliarySeparation

/-- Evaluating a finitely supported integral vector against the extended
state agrees with restricting its coordinates and applying the functional. -/
theorem linearCombination_finiteCoordinateState {S : Type*}
    (H : Finset S) (L : (H → ℝ) →ₗ[ℝ] ℝ) (v : S →₀ ℤ) :
    Finsupp.linearCombination ℤ (finiteCoordinateState H L) v =
      L (fun j : H ↦ (v j : ℝ)) := by
  classical
  induction v using Finsupp.induction with
  | zero =>
    simp only [map_zero, Finsupp.zero_apply, Int.cast_zero]
    exact (L.map_zero).symm
  | single_add x n v _ _ ih =>
    rw [map_add, Finsupp.linearCombination_single, ih]
    have hsingle :
        (fun j : H ↦ ((Finsupp.single x n : S →₀ ℤ) j : ℝ)) =
          n • (fun j : H ↦ if (j : S) = x then (1 : ℝ) else 0) := by
      funext j
      by_cases hj : (j : S) = x
      · simp [hj]
      · simp [hj]
    have hadd :
        (fun j : H ↦ ((Finsupp.single x n + v) j : ℝ)) =
          (fun j : H ↦ ((Finsupp.single x n : S →₀ ℤ) j : ℝ)) +
            (fun j : H ↦ (v j : ℝ)) := by
      funext j
      simp
    rw [hadd, map_add, hsingle, map_zsmul]
    rfl

end MatrixMultiplication.AuxiliarySeparation

end

end OAI
end

section
-- module Solutions.OAIQ683EF.MatrixMultiplication_AuxiliarySeparation_Spectrum_NormalizedStates
attribute [-instance] _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.totalSpace_t2 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Compact convex spaces of normalized additive states

These are the closed linear constraints in Appendix A. The nonemptiness of
this state space, and its instantiation by the tensor restriction semiring,
are separate statements.
-/

noncomputable section

namespace MatrixMultiplication.AuxiliarySeparation

open Set

variable {S : Type*} [CommSemiring S] [Preorder S]

theorem normalizedStates_isClosed (R : S → ℝ) (d : S) (k : ℝ) :
    IsClosed (normalizedStates R d k) := by
  unfold normalizedStates
  have hb : IsClosed {f : S → ℝ | ∀ x, 0 ≤ f x ∧ f x ≤ R x} := by
    simp only [ofPred_forall]
    apply isClosed_iInter
    intro x
    exact (isClosed_le continuous_const (continuous_apply x)).inter
      (isClosed_le (continuous_apply x) continuous_const)
  have hn : IsClosed {f : S → ℝ | f 1 = 1} :=
    isClosed_eq (continuous_apply 1) continuous_const
  have ha : IsClosed {f : S → ℝ | ∀ x y, f (x + y) = f x + f y} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_eq (continuous_apply (x + y))
        ((continuous_apply x).add (continuous_apply y))
  have hm : IsClosed {f : S → ℝ | ∀ x y, x ≤ y → f x ≤ f y} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_iInter fun _ => isClosed_le (continuous_apply x) (continuous_apply y)
  have hd : IsClosed {f : S → ℝ | ∀ x, k * f x ≤ f (d * x)} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun x =>
      isClosed_le (continuous_const.mul (continuous_apply x)) (continuous_apply (d * x))
  exact hb.inter (hn.inter (ha.inter (hm.inter hd)))

theorem normalizedStates_isCompact (R : S → ℝ) (d : S) (k : ℝ) :
    IsCompact (normalizedStates R d k) := by
  apply (isCompact_univ_pi (fun x => isCompact_Icc (a := (0 : ℝ)) (b := R x))).of_isClosed_subset
    (normalizedStates_isClosed R d k)
  intro f hf x _
  exact hf.1 x

theorem normalizedStates_convex (R : S → ℝ) (d : S) (k : ℝ) :
    Convex ℝ (normalizedStates R d k) := by
  intro f hf g hg a b ha hb hab
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    change 0 ≤ a * f x + b * g x ∧ a * f x + b * g x ≤ R x
    constructor
    · exact add_nonneg (mul_nonneg ha (hf.1 x).1) (mul_nonneg hb (hg.1 x).1)
    · calc
        a * f x + b * g x ≤ a * R x + b * R x :=
          add_le_add (mul_le_mul_of_nonneg_left (hf.1 x).2 ha)
            (mul_le_mul_of_nonneg_left (hg.1 x).2 hb)
        _ = R x := by rw [← add_mul, hab, one_mul]
  · change a * f 1 + b * g 1 = 1
    rw [hf.2.1, hg.2.1, mul_one, mul_one, hab]
  · intro x y
    change a * f (x + y) + b * g (x + y) =
      (a * f x + b * g x) + (a * f y + b * g y)
    rw [hf.2.2.1, hg.2.2.1]
    ring
  · intro x y hxy
    exact add_le_add (mul_le_mul_of_nonneg_left (hf.2.2.2.1 x y hxy) ha)
      (mul_le_mul_of_nonneg_left (hg.2.2.2.1 x y hxy) hb)
  · intro x
    change k * (a * f x + b * g x) ≤ a * f (d * x) + b * g (d * x)
    calc
      k * (a * f x + b * g x) = a * (k * f x) + b * (k * g x) := by ring
      _ ≤ a * f (d * x) + b * g (d * x) :=
        add_le_add (mul_le_mul_of_nonneg_left (hf.2.2.2.2 x) ha)
          (mul_le_mul_of_nonneg_left (hg.2.2.2.2 x) hb)

theorem state_zero {R : S → ℝ} {d : S} {k : ℝ} {f : S → ℝ}
    (hf : f ∈ normalizedStates R d k) : f 0 = 0 := by
  have h := hf.2.2.1 0 0
  rw [zero_add] at h
  linarith

theorem state_nat_mul {R : S → ℝ} {d : S} {k : ℝ} {f : S → ℝ}
    (hf : f ∈ normalizedStates R d k) (n : ℕ) (x : S) :
    f ((n : S) * x) = (n : ℝ) * f x := by
  induction n with
  | zero => simp [state_zero hf]
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, hf.2.2.1, ih]
    push_cast
    ring

theorem state_one_le {R : S → ℝ} {d : S} {k : ℝ} {f : S → ℝ}
    (hf : f ∈ normalizedStates R d k) {z : S} (hz : 1 ≤ z) : 1 ≤ f z := by
  simpa only [hf.2.1] using hf.2.2.2.1 1 z hz

/-- Translation followed by normalization preserves every state constraint.
The two order hypotheses are exactly those supplied by tensor multiplication
and the finite rank bound in the restriction semiring. -/
theorem state_rescale {R : S → ℕ} {d : S} {k : ℝ} {f : S → ℝ}
    (hf : f ∈ normalizedStates (fun x => (R x : ℝ)) d k) (z : S)
    (hz : 1 ≤ z)
    (hmulmono : ∀ x y : S, x ≤ y → z * x ≤ z * y)
    (hdom : ∀ x : S, z * x ≤ (R x : S) * z) :
    (fun x => f (z * x) / f z) ∈ normalizedStates (fun x => (R x : ℝ)) d k := by
  have hfz : 0 < f z := lt_of_lt_of_le zero_lt_one (state_one_le hf hz)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    refine ⟨div_nonneg (hf.1 (z * x)).1 hfz.le, ?_⟩
    apply (div_le_iff₀ hfz).mpr
    have h := hf.2.2.2.1 (z * x) ((R x : S) * z) (hdom x)
    simpa only [state_nat_mul hf] using h
  · simp [mul_one, ne_of_gt hfz]
  · intro x y
    change f (z * (x + y)) / f z = f (z * x) / f z + f (z * y) / f z
    rw [mul_add, hf.2.2.1, add_div]
  · intro x y hxy
    exact div_le_div_of_nonneg_right (hf.2.2.2.1 _ _ (hmulmono x y hxy)) hfz.le
  · intro x
    have h := hf.2.2.2.2 (z * x)
    have hc : d * (z * x) = z * (d * x) := by ring
    rw [hc] at h
    simpa only [mul_div_assoc] using div_le_div_of_nonneg_right h hfz.le

end MatrixMultiplication.AuxiliarySeparation

end

end OAI
end

section
-- module Solutions.OAIQ683EF.MatrixMultiplication_AuxiliarySeparation_Spectrum_MultiplicativeStates
attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.totalSpace_t2 _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Multiplicative states obtained by normalizing translates of additive states. -/

noncomputable section

namespace MatrixMultiplication.AuxiliarySeparation

open Set

variable {S : Type*} [CommSemiring S]

theorem normalizedTranslate_continuousOn {K : Set (S → ℝ)} (z : S)
    (hz : ∀ f ∈ K, f z ≠ 0) :
    Continuous (fun f : K => normalizedTranslate z f.val) := by
  apply continuous_pi
  intro x
  exact ((continuous_apply (z * x)).comp continuous_subtype_val).div
    ((continuous_apply z).comp continuous_subtype_val) (fun f => hz f.val f.property)

theorem frozenConstraint_isClosed (z : S) (c : ℝ) :
    IsClosed (frozenConstraint z c) := by
  unfold frozenConstraint
  simp only [ofPred_forall]
  exact isClosed_iInter fun x =>
    isClosed_eq (continuous_apply (z * x)) (continuous_const.mul (continuous_apply x))

theorem frozenSlice_isCompact {C : Set (S → ℝ)} (hC : IsCompact C) (z : S) (c : ℝ) :
    IsCompact (frozenSlice C z c) :=
  hC.inter_right (frozenConstraint_isClosed z c)

theorem frozenConstraint_convex (z : S) (c : ℝ) :
    Convex ℝ (frozenConstraint z c) := by
  intro f hf g hg a b _ _ _ x
  change a * f (z * x) + b * g (z * x) = c * (a * f x + b * g x)
  rw [hf x, hg x]
  ring

theorem frozenSlice_convex {C : Set (S → ℝ)} (hC : Convex ℝ C) (z : S) (c : ℝ) :
    Convex ℝ (frozenSlice C z c) :=
  hC.inter (frozenConstraint_convex z c)

theorem normalizedTranslate_mem_frozenConstraint {z w : S} {c : ℝ} {f : S → ℝ}
    (hf : f ∈ frozenConstraint z c) :
    normalizedTranslate w f ∈ frozenConstraint z c := by
  intro x
  change f (w * (z * x)) / f w = c * (f (w * x) / f w)
  rw [show w * (z * x) = z * (w * x) by ac_rfl, hf (w * x)]
  ring

theorem frozenSlice_mapsTo_normalizedTranslate {C : Set (S → ℝ)} {z w : S} {c : ℝ}
    (hC : MapsTo (normalizedTranslate w) C C) :
    MapsTo (normalizedTranslate w) (frozenSlice C z c) (frozenSlice C z c) := by
  intro f hf
  exact ⟨hC hf.1, normalizedTranslate_mem_frozenConstraint hf.2⟩

theorem frozenConstraint_value {z : S} {c : ℝ} {f : S → ℝ}
    (hf : f ∈ frozenConstraint z c) (hf1 : f 1 = 1) : f z = c := by
  simpa only [mul_one, hf1] using hf 1

theorem normalizedTranslate_eq_mem_frozenConstraint {z : S} {f : S → ℝ}
    (hfz : f z ≠ 0) (hf : normalizedTranslate z f = f) :
    f ∈ frozenConstraint z (f z) := by
  intro x
  have hx : f (z * x) / f z = f x := congrFun hf x
  exact (div_eq_iff hfz).mp hx |>.trans (mul_comm _ _)

theorem normalizedTranslate_eq_nonzero {z : S} {f : S → ℝ}
    (hf1 : f 1 = 1) (hf : normalizedTranslate z f = f) : f z ≠ 0 := by
  intro hfz
  have hx := congrFun hf 1
  simp [normalizedTranslate, hfz, hf1] at hx

theorem normalizedTranslate_eq_mem_frozenConstraint_of_normalized {z : S} {f : S → ℝ}
    (hf1 : f 1 = 1) (hf : normalizedTranslate z f = f) :
    f ∈ frozenConstraint z (f z) :=
  normalizedTranslate_eq_mem_frozenConstraint (normalizedTranslate_eq_nonzero hf1 hf) hf

theorem normalizedTranslate_eq_mem_frozenSlice {C : Set (S → ℝ)} {z : S} {f : S → ℝ}
    (hfC : f ∈ C) (hf1 : f 1 = 1) (hf : normalizedTranslate z f = f) :
    f ∈ frozenSlice C z (f z) :=
  ⟨hfC, normalizedTranslate_eq_mem_frozenConstraint_of_normalized hf1 hf⟩

/-- Every finite collection of multiplication identities holds throughout a
nonempty compact convex subset that remains invariant under all translates. -/
theorem exists_finite_multiplicative_slice {K : Set (S → ℝ)}
    (hKcompact : IsCompact K) (hKconvex : Convex ℝ K) (hKne : K.Nonempty)
    (hKnorm : ∀ f ∈ K, f 1 = 1)
    (hKnonzero : ∀ f ∈ K, ∀ z : S, z ≠ 0 → f z ≠ 0)
    (hKmap : ∀ z : S, z ≠ 0 → MapsTo (normalizedTranslate z) K K)
    (t : Finset {z : S // z ≠ 0}) :
    ∃ C : Set (S → ℝ), C ⊆ K ∧ C.Nonempty ∧ IsCompact C ∧ Convex ℝ C ∧
      (∀ z : S, z ≠ 0 → MapsTo (normalizedTranslate z) C C) ∧
      ∀ f ∈ C, ∀ z ∈ t, ∀ x, f (z.val * x) = f z.val * f x := by
  classical
  induction t using Finset.induction_on with
  | empty =>
      exact ⟨K, Subset.rfl, hKne, hKcompact, hKconvex, hKmap, by simp⟩
  | @insert z t hzt ih =>
      obtain ⟨C, hCK, hCne, hCcompact, hCconvex, hCmap, hCt⟩ := ih
      let P : C → C := fun f =>
        ⟨normalizedTranslate z.val f.val, hCmap z.val z.property f.property⟩
      have hP : Continuous P := by
        apply Continuous.subtype_mk
        exact normalizedTranslate_continuousOn z.val
          (fun f hf => hKnonzero f (hCK hf) z.val z.property)
      obtain ⟨g, hg⟩ := compact_convex_fixedPoint_of_continuous
        hCcompact hCconvex hCne P hP
      have hg' : normalizedTranslate z.val g.val = g.val := congrArg Subtype.val hg
      let c : ℝ := g.val z.val
      let D := frozenSlice C z.val c
      have hDC : D ⊆ C := fun _ hf => hf.1
      have hDK : D ⊆ K := hDC.trans hCK
      refine ⟨D, hDK, ?_, frozenSlice_isCompact hCcompact z.val c,
        frozenSlice_convex hCconvex z.val c, ?_, ?_⟩
      · exact ⟨g.val, normalizedTranslate_eq_mem_frozenSlice g.property
          (hKnorm g.val (hCK g.property)) hg'⟩
      · intro w hw
        exact frozenSlice_mapsTo_normalizedTranslate (hCmap w hw)
      · intro f hf w hw x
        rcases Finset.mem_insert.mp hw with rfl | hwt
        · have hfc : f w.val = c := frozenConstraint_value hf.2 (hKnorm f (hDK hf))
          rw [hfc]
          exact hf.2 x
        · exact hCt f (hDC hf) w hwt x

/-- A compact convex normalized state space invariant under multiplication
translates contains a multiplicative state. Frozen eigenvalue slices preserve
convexity at each finite fixed-point step. -/
theorem exists_multiplicative_of_invariant_states {K : Set (S → ℝ)}
    (hKcompact : IsCompact K) (hKconvex : Convex ℝ K) (hKne : K.Nonempty)
    (hKnorm : ∀ f ∈ K, f 1 = 1) (hKzero : ∀ f ∈ K, f 0 = 0)
    (hKnonzero : ∀ f ∈ K, ∀ z : S, z ≠ 0 → f z ≠ 0)
    (hKmap : ∀ z : S, z ≠ 0 → MapsTo (normalizedTranslate z) K K) :
    ∃ f ∈ K, ∀ x y, f (x * y) = f x * f y := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp hKcompact
  let F : {z : S // z ≠ 0} → Set K :=
    fun z => {f | ∀ x, f.val (z.val * x) = f.val z.val * f.val x}
  have hFclosed (z : {z : S // z ≠ 0}) : IsClosed (F z) := by
    change IsClosed {f : K | ∀ x, f.val (z.val * x) = f.val z.val * f.val x}
    simp only [ofPred_forall]
    exact isClosed_iInter fun x =>
      isClosed_eq ((continuous_apply (z.val * x)).comp continuous_subtype_val)
        (((continuous_apply z.val).comp continuous_subtype_val).mul
          ((continuous_apply x).comp continuous_subtype_val))
  have hFfinite (t : Finset {z : S // z ≠ 0}) : (⋂ z ∈ t, F z).Nonempty := by
    obtain ⟨C, hCK, hCne, _, _, _, hCt⟩ := exists_finite_multiplicative_slice
      hKcompact hKconvex hKne hKnorm hKnonzero hKmap t
    obtain ⟨f, hf⟩ := hCne
    refine ⟨⟨f, hCK hf⟩, ?_⟩
    simp only [mem_iInter]
    intro z hz
    exact hCt f hf z hz
  obtain ⟨f, hf⟩ := CompactSpace.iInter_nonempty hFclosed hFfinite
  refine ⟨f.val, f.property, fun x y => ?_⟩
  by_cases hx : x = 0
  · simp [hx, hKzero f.val f.property]
  · exact mem_iInter.mp hf ⟨x, hx⟩ y

/-- Appendix A.2 for a ranked restriction semiring: once the preliminary
normalized state set is nonempty, it contains a multiplicative state. -/
theorem normalizedStates_exists_multiplicative [Preorder S]
    (R : S → ℕ) (d : S) (k : ℝ)
    (hunit : ∀ z : S, z ≠ 0 → 1 ≤ z)
    (hmulmono : ∀ z x y : S, x ≤ y → z * x ≤ z * y)
    (hdom : ∀ z x : S, z * x ≤ (R x : S) * z)
    (hne : (normalizedStates (fun x => (R x : ℝ)) d k).Nonempty) :
    ∃ f ∈ normalizedStates (fun x => (R x : ℝ)) d k,
      ∀ x y, f (x * y) = f x * f y := by
  apply exists_multiplicative_of_invariant_states
    (normalizedStates_isCompact _ d k) (normalizedStates_convex _ d k) hne
  · exact fun _ hf => hf.2.1
  · exact fun _ hf => state_zero hf
  · intro f hf z hz
    exact ne_of_gt (lt_of_lt_of_le zero_lt_one (state_one_le hf (hunit z hz)))
  · intro z hz f hf
    exact state_rescale hf z (hunit z hz) (hmulmono z) (hdom z)

/-- The multiplicative state as a normalized monotone semiring homomorphism,
with the original rank bounds and detector inequality preserved. -/
theorem exists_monotone_semiringHom_of_normalizedStates [Preorder S]
    (R : S → ℕ) (d : S) (k : ℝ)
    (hunit : ∀ z : S, z ≠ 0 → 1 ≤ z)
    (hmulmono : ∀ z x y : S, x ≤ y → z * x ≤ z * y)
    (hdom : ∀ z x : S, z * x ≤ (R x : S) * z)
    (hne : (normalizedStates (fun x => (R x : ℝ)) d k).Nonempty) :
    ∃ χ : S →+* ℝ, Monotone χ ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ R x) ∧ k ≤ χ d := by
  obtain ⟨f, hf, hfmul⟩ :=
    normalizedStates_exists_multiplicative R d k hunit hmulmono hdom hne
  let χ : S →+* ℝ :=
    { toFun := f
      map_zero' := state_zero hf
      map_one' := hf.2.1
      map_add' := hf.2.2.1
      map_mul' := hfmul }
  refine ⟨χ, ?_, hf.1, ?_⟩
  · intro x y hxy
    exact hf.2.2.2.1 x y hxy
  · simpa only [χ, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      mul_one, hf.2.1] using hf.2.2.2.2 1

end MatrixMultiplication.AuxiliarySeparation

end

end OAI
end

section
-- module Solutions.OAIQ683EF.MatrixMultiplication_AuxiliarySeparation_Spectrum_StateObstruction
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.deckAction _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.totalSpace_t2 _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!+# Finite obstructions to normalized additive states

The state equations are homogeneous integer inequalities, except for the
normalization at the unit. Their finite certificates are interpreted in the
additive group completion, preserving catalysts in the original semiring.
-/

noncomputable section

namespace MatrixMultiplication.AuxiliarySeparation

open Set

variable {S : Type*} [CommSemiring S] [Preorder S]

omit [CommSemiring S] [Preorder S] in
theorem statePairing_apply (f : S → ℝ) (v : S →₀ ℤ) :
    statePairing f v = ∑ x ∈ v.support, (v x : ℝ) * f x := by
  simp [statePairing, Finsupp.linearCombination_apply, Finsupp.sum, zsmul_eq_mul]

omit [CommSemiring S] [Preorder S] in
theorem continuous_statePairing (v : S →₀ ℤ) :
    Continuous (fun f : S → ℝ ↦ statePairing f v) := by
  simp only [statePairing_apply]
  exact continuous_finsetSum _ fun x _ ↦ continuous_const.mul (continuous_apply x)

theorem normalizedStates_iff_stateConstraint (R : S → ℕ) (d : S) (k : ℕ)
    (f : S → ℝ) :
    f ∈ normalizedStates (fun x ↦ (R x : ℝ)) d k ↔
      f 1 = 1 ∧ ∀ c : StateConstraint S, 0 ≤ statePairing f (stateConstraintVector R d k c) := by
  classical
  constructor
  · intro hf
    refine ⟨hf.2.1, ?_⟩
    intro c
    cases c with
    | lower x => simpa [stateConstraintVector] using (hf.1 x).1
    | upper x =>
      simp only [stateConstraintVector, map_sub, statePairing_single, Int.cast_natCast,
        Int.cast_one, one_mul, hf.2.1, mul_one, sub_nonneg]
      exact (hf.1 x).2
    | addPos x y => simp [stateConstraintVector, hf.2.2.1]
    | addNeg x y => simp [stateConstraintVector, hf.2.2.1]
    | order x y h => simpa [stateConstraintVector, sub_nonneg] using hf.2.2.2.1 x y h
    | detector x => simpa [stateConstraintVector, sub_nonneg] using hf.2.2.2.2 x
  · rintro ⟨hn, hc⟩
    refine ⟨?_, hn, ?_, ?_, ?_⟩
    · intro x
      constructor
      · simpa [stateConstraintVector] using hc (.lower x)
      · simpa [stateConstraintVector, hn, sub_nonneg] using hc (.upper x)
    · intro x y
      have hp := hc (.addPos x y)
      have hm := hc (.addNeg x y)
      simp [stateConstraintVector] at hp hm
      linarith
    · intro x y hxy
      simpa [stateConstraintVector, sub_nonneg] using hc (.order x y hxy)
    · intro x
      simpa [stateConstraintVector, sub_nonneg] using hc (.detector x)

theorem stateConstraintLower_le_upper (R : S → ℕ)
    (hzero : ∀ x : S, 0 ≤ x) (hbound : ∀ x : S, x ≤ (R x : S))
    (c : StateConstraint S) :
    stateConstraintLower c ≤ stateConstraintUpper R c := by
  cases c with
  | lower x => exact hzero x
  | upper x => exact hbound x
  | order _ _ h => exact h
  | addPos _ _ => exact le_rfl
  | addNeg _ _ => exact le_rfl
  | detector _ => exact le_rfl

/-- Interpreting a constraint in the group completion separates its ordinary
order difference from its detector difference. -/
theorem stateConstraintVector_completion (R : S → ℕ) (d : S) (k : ℕ)
    (c : StateConstraint S) :
    Finsupp.linearCombination ℤ (Algebra.GrothendieckAddGroup.of (M := S))
        (stateConstraintVector R d k c) =
      Algebra.GrothendieckAddGroup.of (stateConstraintUpper R c) -
        Algebra.GrothendieckAddGroup.of (stateConstraintLower c) +
      Algebra.GrothendieckAddGroup.of (d * stateConstraintDetector c) -
        k • Algebra.GrothendieckAddGroup.of (stateConstraintDetector c) := by
  classical
  have hcast (n : ℕ) : Algebra.GrothendieckAddGroup.of (n : S) =
      n • Algebra.GrothendieckAddGroup.of (1 : S) := by
    rw [← nsmul_one, map_nsmul]
  cases c <;>
    simp [stateConstraintVector, stateConstraintLower, stateConstraintUpper,
      stateConstraintDetector, hcast, Nat.cast_smul_eq_nsmul, map_add] <;> abel

/-- In the absence of a catalytic obstruction, no positive multiple of the
negative unit is a natural combination of state-constraint vectors. -/
theorem no_stateConstraint_certificate (R : S → ℕ) (d : S) (k : ℕ)
    (hzero : ∀ x : S, 0 ≤ x) (hbound : ∀ x : S, x ≤ (R x : S))
    (hadd : ∀ a b c e : S, a ≤ b → c ≤ e → a + c ≤ b + e)
    (hno : ∀ (D s : S) (m : ℕ), 0 < m →
      ¬D + (m : S) + d * s ≤ D + (k : S) * s)
    {I : Type*} [Fintype I] (cs : I → StateConstraint S) :
    ¬∃ m : ℕ, 0 < m ∧ ∃ n : I → ℕ,
      ∑ i, n i • stateConstraintVector R d k (cs i) =
        -(m : ℤ) • Finsupp.single (1 : S) (1 : ℤ) := by
  classical
  rintro ⟨m, hm, n, hn⟩
  have heq := congrArg
    (Finsupp.linearCombination ℤ (Algebra.GrothendieckAddGroup.of (M := S))) hn
  simp only [map_sum, map_nsmul, map_smul, Finsupp.linearCombination_single,
    one_smul, stateConstraintVector_completion] at heq
  obtain ⟨D, hD⟩ := exists_catalyst_of_completion_sum_eq hadd m k d n
    (fun i ↦ stateConstraintLower (cs i)) (fun i ↦ stateConstraintUpper R (cs i))
    (fun i ↦ stateConstraintDetector (cs i))
    (fun i ↦ stateConstraintLower_le_upper R hzero hbound (cs i)) heq.symm
  exact hno D _ m hm hD

/-- Every finite family of constraints supported on `H` has a normalized
solution that vanishes outside `H`, provided no positive catalyst exists. -/
theorem finite_stateConstraint_solution (R : S → ℕ) (d : S) (k : ℕ)
    (hzero : ∀ x : S, 0 ≤ x) (hbound : ∀ x : S, x ≤ (R x : S))
    (hadd : ∀ a b c e : S, a ≤ b → c ≤ e → a + c ≤ b + e)
    (hno : ∀ (D s : S) (m : ℕ), 0 < m →
      ¬D + (m : S) + d * s ≤ D + (k : S) * s)
    {I : Type*} [Fintype I] (cs : I → StateConstraint S) (H : Finset S) (hOne : (1 : S) ∈ H)
    (hH : ∀ i, (stateConstraintVector R d k (cs i)).support ⊆ H) :
    ∃ f : S → ℝ, f 1 = 1 ∧
      (∀ i, 0 ≤ statePairing f (stateConstraintVector R d k (cs i))) ∧
      ∀ x ∉ H, f x = 0 := by
  classical
  let A : I → H → ℤ := fun i j ↦ stateConstraintVector R d k (cs i) j
  let u : H → ℤ := fun j ↦ (Finsupp.single (1 : S) (1 : ℤ)) j
  have hcert : ¬∃ m : ℕ, 0 < m ∧ ∃ n : I → ℕ,
      ∀ j, ∑ i, (n i : ℤ) * A i j = -(m : ℤ) * u j := by
    rintro ⟨m, hm, n, hn⟩
    apply no_stateConstraint_certificate R d k hzero hbound hadd hno cs
    refine ⟨m, hm, n, ?_⟩
    ext x
    by_cases hx : x ∈ H
    · have heq := hn ⟨x, hx⟩
      by_cases hx1 : (1 : S) = x <;>
        simpa [A, u, Finsupp.coe_finsetSum, Finset.sum_apply,
          Finsupp.smul_apply, nsmul_eq_mul, zsmul_eq_mul, Finsupp.single_apply, hx1] using heq
    · have hz : ∀ i, stateConstraintVector R d k (cs i) x = 0 := by
        intro i
        apply Finsupp.notMem_support_iff.mp
        exact fun h ↦ hx (hH i h)
      simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
        hz, smul_zero, Finset.sum_const_zero]
      have hx1 : x ≠ 1 := by
        rintro rfl
        exact hx hOne
      simp [hx1]
  obtain ⟨L, hLu, hLA⟩ :=
    exists_normalized_nonneg_linear_of_no_nat_certificate A u hcert
  let f := finiteCoordinateState H L
  refine ⟨f, ?_, ?_, ?_⟩
  · have heq := linearCombination_finiteCoordinateState H L
      (Finsupp.single (1 : S) (1 : ℤ))
    simpa [f, u] using heq.trans hLu
  · intro i
    simpa only [statePairing, f, linearCombination_finiteCoordinateState, A] using hLA i
  · intro x hx
    exact finiteCoordinateState_eq_zero_of_not_mem H L hx

/-- A finite collection of state constraints can be solved while keeping all
coordinates in their rank intervals. -/
theorem bounded_finite_stateConstraint_solution (R : S → ℕ) (d : S) (k : ℕ)
    (hzero : ∀ x : S, 0 ≤ x) (hbound : ∀ x : S, x ≤ (R x : S))
    (hadd : ∀ a b c e : S, a ≤ b → c ≤ e → a + c ≤ b + e)
    (hno : ∀ (D s : S) (m : ℕ), 0 < m →
      ¬D + (m : S) + d * s ≤ D + (k : S) * s)
    (F : Finset (StateConstraint S)) :
    ∃ f : S → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ R x) ∧ f 1 = 1 ∧
      ∀ c ∈ F, 0 ≤ statePairing f (stateConstraintVector R d k c) := by
  classical
  let H : Finset S := insert 1 (F.biUnion fun c ↦ (stateConstraintVector R d k c).support)
  have hOne : (1 : S) ∈ H := Finset.mem_insert_self _ _
  let cs : F ⊕ (Bool × H) → StateConstraint S
    | .inl c => c
    | .inr (false, x) => .lower x
    | .inr (true, x) => .upper x
  have hH : ∀ i, (stateConstraintVector R d k (cs i)).support ⊆ H := by
    intro i a ha
    cases i with
    | inl c =>
      exact Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨c, c.property, ha⟩)
    | inr i =>
      rcases i with ⟨tag, x⟩
      by_contra hnot
      have ha1 : a ≠ 1 := by
        rintro rfl
        exact hnot hOne
      have hax : a ≠ (x : S) := by
        rintro rfl
        exact hnot x.property
      have ha0 := Finsupp.mem_support_iff.mp ha
      cases tag <;>
        simp [cs, stateConstraintVector, ha1, hax] at ha0
  obtain ⟨f, hf1, hfc, hfzero⟩ :=
    finite_stateConstraint_solution R d k hzero hbound hadd hno cs H hOne hH
  refine ⟨f, ?_, hf1, ?_⟩
  · intro x
    by_cases hx : x ∈ H
    · have hlo := hfc (.inr (false, ⟨x, hx⟩))
      have hhi := hfc (.inr (true, ⟨x, hx⟩))
      constructor
      · simpa [cs, stateConstraintVector] using hlo
      · simpa [cs, stateConstraintVector, hf1, sub_nonneg] using hhi
    · rw [hfzero x hx]
      exact ⟨le_rfl, Nat.cast_nonneg _⟩
  · intro c hc
    exact hfc (.inl ⟨c, hc⟩)

/-- Absence of positive scalar-gain catalysts guarantees the existence of a
normalized additive monotone state satisfying the detector inequality. -/
theorem normalizedStates_nonempty_of_no_catalyst (R : S → ℕ) (d : S) (k : ℕ)
    (hzero : ∀ x : S, 0 ≤ x) (hbound : ∀ x : S, x ≤ (R x : S))
    (hadd : ∀ a b c e : S, a ≤ b → c ≤ e → a + c ≤ b + e)
    (hno : ∀ (D s : S) (m : ℕ), 0 < m →
      ¬D + (m : S) + d * s ≤ D + (k : S) * s) :
    (normalizedStates (fun x ↦ (R x : ℝ)) d k).Nonempty := by
  let B : Set (S → ℝ) := {f | ∀ x, 0 ≤ f x ∧ f x ≤ R x}
  let K : Set (S → ℝ) := B ∩ {f | f 1 = 1}
  let t : StateConstraint S → Set (S → ℝ) :=
    fun c ↦ {f | 0 ≤ statePairing f (stateConstraintVector R d k c)}
  have hBcompact : IsCompact B :=
    isCompact_pi_infinite (fun x ↦ isCompact_Icc (a := (0 : ℝ)) (b := (R x : ℝ)))
  have hKcompact : IsCompact K :=
    hBcompact.inter_right (isClosed_eq (continuous_apply 1) continuous_const)
  have htclosed : ∀ c, IsClosed (t c) := fun c ↦
    isClosed_le continuous_const (continuous_statePairing (stateConstraintVector R d k c))
  have hfinite : ∀ F : Finset (StateConstraint S), (K ∩ ⋂ c ∈ F, t c).Nonempty := by
    intro F
    obtain ⟨f, hfb, hf1, hfc⟩ :=
      bounded_finite_stateConstraint_solution R d k hzero hbound hadd hno F
    refine ⟨f, ⟨hfb, hf1⟩, ?_⟩
    simp only [Set.mem_iInter]
    exact hfc
  obtain ⟨f, hfK, hft⟩ := hKcompact.inter_iInter_nonempty t htclosed hfinite
  refine ⟨f, (normalizedStates_iff_stateConstraint R d k f).mpr ?_⟩
  exact ⟨hfK.2, fun c ↦ Set.mem_iInter.mp hft c⟩

end MatrixMultiplication.AuxiliarySeparation

end

end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_ChordGraph_ChordGeometry
attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_add _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_nsmul _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_single _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_unitChord _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uncrossing chords of a polygon

For four cyclically ordered vertices, each adjacent matching preserves all
incident widths. Replacing the crossing by either adjacent matching strictly
decreases the sum of the chord potentials, weighted by their bit widths.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace ChordGraph

noncomputable section

variable {k : ℕ}

private theorem weightedSum_apply (weight : Chord k → ℕ) (g : Widths k) :
    weightedSum weight g = ∑ e ∈ g.support, weight e * g e := rfl

theorem potential_le_total (g : Widths k) : potential g ≤ k * k * total g := by
  classical
  simp only [total, potential, weightedSum_apply, one_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => Nat.mul_le_mul_right _ ?_
  exact Nat.mul_le_mul (le_trans (Nat.sub_le _ _) e.1.2.isLt.le) (Nat.sub_le _ _)

variable {a b c d : Fin k}

variable (hab : a < b) (hbc : b < c) (hcd : c < d)

theorem load_parallel_eq_crossing (i : Fin k) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    load i (parallel hab hbc hcd) = load i (crossing hab hbc hcd) := by
  simp only [parallel, crossing, unitChord, map_add, load_single, edge, mul_one]
  ac_rfl

theorem load_nested_eq_crossing (i : Fin k) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    load i (nested hab hbc hcd) = load i (crossing hab hbc hcd) := by
  simp only [nested, crossing, unitChord, map_add, load_single, edge, mul_one]
  ac_rfl

/-- Both potential differences, in terms of the four cyclic gaps. -/
theorem potential_uncrossing_gaps :
    potential (crossing hab hbc hcd) = potential (parallel hab hbc hcd) +
      2 * (c.val - b.val) * (k - (d.val - a.val)) ∧
    potential (crossing hab hbc hcd) = potential (nested hab hbc hcd) +
      2 * (b.val - a.val) * (d.val - c.val) := by
  let x := b.val - a.val
  let y := c.val - b.val
  let z := d.val - c.val
  let t := k - (d.val - a.val)
  have hab' := show a.val < b.val from hab
  have hbc' := show b.val < c.val from hbc
  have hcd' := show c.val < d.val from hcd
  have hdk := d.isLt
  simp only [crossing, parallel, nested, map_add, unitChord, potential_single, mul_one,
    chordPotential, edge]
  rw [show c.val - a.val = x + y by dsimp [x, y]; omega,
      show d.val - b.val = y + z by dsimp [y, z]; omega,
      show k - (x + y) = z + t by dsimp [x, y, z, t]; omega,
      show k - (y + z) = t + x by dsimp [x, y, z, t]; omega,
      show k - (b.val - a.val) = y + z + t by dsimp [y, z, t]; omega,
      show k - (d.val - c.val) = t + x + y by dsimp [t, x, y]; omega,
      show k - (c.val - b.val) = z + t + x by dsimp [z, t, x]; omega]
  change (x + y) * (z + t) + (y + z) * (t + x) =
      x * (y + z + t) + z * (t + x + y) + 2 * y * t ∧
    (x + y) * (z + t) + (y + z) * (t + x) =
      (d.val - a.val) * t + y * (z + t + x) + 2 * x * z
  rw [show d.val - a.val = x + y + z by dsimp [x, y, z]; omega]
  constructor <;> ring

theorem potential_parallel_lt_crossing :
    potential (parallel hab hbc hcd) < potential (crossing hab hbc hcd) := by
  rw [(potential_uncrossing_gaps hab hbc hcd).1]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos
    (Nat.mul_pos (by decide) (Nat.sub_pos_of_lt (show b.val < c.val from hbc)))
    (Nat.sub_pos_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) d.isLt)))

theorem potential_nested_lt_crossing :
    potential (nested hab hbc hcd) < potential (crossing hab hbc hcd) := by
  rw [(potential_uncrossing_gaps hab hbc hcd).2]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos
    (Nat.mul_pos (by decide) (Nat.sub_pos_of_lt (show a.val < b.val from hab)))
    (Nat.sub_pos_of_lt (show c.val < d.val from hcd)))

end
end ChordGraph

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_ChordGraph_ChordPeeling
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_add _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_nsmul _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_single _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_unitChord _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Removing crossing bundles

In the uncrossing induction a large crossing supplies a common number of bits
on each of its two diagonals. If no such crossing exists, discarding bundles
below the threshold leaves a noncrossing graph.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace ChordGraph

variable {k : ℕ}

theorem total_eq_sum (g : Widths k) : total g = ∑ e, g e := by
  conv_lhs => rw [← Finsupp.univ_sum_single g]
  simp only [map_sum, total_single]

/-- Split off the light bundles when the heavy ones do not cross. -/
theorem split_of_no_large_crossing (g : Widths k) (N : ℕ)
    (h : ∀ {a b c d : Fin k} (hab : a < b) (hbc : b < c) (hcd : c < d),
      ¬ (N ≤ g (edge a c (hab.trans hbc)) ∧ N ≤ g (edge b d (hbc.trans hcd)))) :
    ∃ s b : Widths k, g = s + b ∧ total s ≤ Fintype.card (Chord k) * N ∧
      Noncrossing b ∧ ∀ i, load i b ≤ load i g := by
  classical
  let s := g.filter (fun e => g e < N)
  let b := g.filter (fun e => ¬ g e < N)
  have hsum : g = s + b := (Finsupp.filter_add_filter_not g _).symm
  refine ⟨s, b, hsum, ?_, ?_, ?_⟩
  · rw [total_eq_sum]
    calc
      ∑ e, s e ≤ ∑ _e : Chord k, N := Finset.sum_le_sum fun e _ => by
        simp only [s, Finsupp.filter_apply]
        split <;> omega
      _ = _ := by simp
  · intro a b' c d hab hbc hcd
    by_cases hac : g (edge a c (hab.trans hbc)) < N
    · exact Or.inl (by simp [b, hac])
    · have hbd : g (edge b' d (hbc.trans hcd)) < N :=
        lt_of_not_ge fun hbd => h hab hbc hcd ⟨Nat.le_of_not_gt hac, hbd⟩
      exact Or.inr (by simp [b, hbd])
  · intro i
    have heq := congrArg (load i) hsum
    rw [map_add] at heq
    omega

/-- Remove the same number of bits from each diagonal of a crossing. -/
theorem exists_peel_crossing (g : Widths k) {a b c d : Fin k}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (j : ℕ)
    (hac : j ≤ g (edge a c (hab.trans hbc))) (hbd : j ≤ g (edge b d (hbc.trans hcd))) :
    ∃ r : Widths k, g = r + j • crossing hab hbc hcd := by
  classical
  let ac := edge a c (hab.trans hbc)
  let bd := edge b d (hbc.trans hcd)
  have hne : ac ≠ bd := fun h => hab.ne (congrArg (fun e : Chord k => e.1.1) h)
  let removed := j • crossing hab hbc hcd
  have hle (e : Chord k) : removed e ≤ g e := by
    change (j • (unitChord ac + unitChord bd)) e ≤ g e
    by_cases hea : e = ac
    · subst e
      simpa [unitChord, Finsupp.single_apply, hne.symm] using hac
    by_cases heb : e = bd
    · subst e
      simpa [unitChord, Finsupp.single_apply, hne] using hbd
    simp [unitChord, Ne.symm hea, Ne.symm heb]
  refine ⟨Finsupp.equivFunOnFinite.symm (fun e => g e - removed e), ?_⟩
  ext e
  exact (Nat.sub_add_cancel (hle e)).symm

end ChordGraph

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_TensorSemiring
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNoZeroDivisorsTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNontrivialTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The semiring of tensors up to mutual restriction

The sites, coefficient semiring, and finite coordinate spaces at each site
are arbitrary. Addition is the block direct sum and multiplication is the
tensor product grouped at each site. Both operations preserve local restriction.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

universe v u w

variable {I : Type u} {K : Type w} [Fintype I] [CommSemiring K]

noncomputable section

variable [Nonempty I]

omit [Nonempty I] in
/-- Both arguments of tensor product are monotone under restriction. -/
theorem mul_mono {X Y U V : TensorClass.{v} I K} (h : X ≤ Y) (g : U ≤ V) :
    X * U ≤ Y * V := by
  induction X using Quotient.inductionOn
  induction Y using Quotient.inductionOn
  induction U using Quotient.inductionOn
  induction V using Quotient.inductionOn
  exact Raw.mul_restricts h g

end
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_ClassComparison
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_add _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_nsmul _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_single _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_unitChord _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_restricts_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofPower_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofRaw_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.coeffValue_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.contractNew_coeff_sum _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_le_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofCoeffs_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_eq_natCast _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_fin_eq_natCast _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.rawWireDistance_self _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.withTrivialHom_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Strict comparison on the nonzero tensor classes

The ground-field comparison theorem is isolated as `StrictSpectralComparison`.
From a restriction to a sum of classes we extract local images in the target's
own format. Distributing powers over the direct sum and retaining its nonzero
images gives the expanded comparison used by the doubling argument.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace SiteTensor

open scoped BigOperators NNReal Classical

universe v u w

variable (I : Type u) (K : Type w) [Fintype I] [Nonempty I] [Field K]

variable {I K}

omit [Nonempty I] in
private theorem split_add (R : Raw.{v} I K) (Y V : TensorClass.{v} I K)
    (h : ofRaw R ≤ Y + V) :
    ∃ A B : (∀ i, R.Leg i) → K, R.coeff = A + B ∧
      ofRaw { R with coeff := A } ≤ Y ∧ ofRaw { R with coeff := B } ≤ V := by
  induction Y using Quotient.inductionOn with | h Y =>
  induction V using Quotient.inductionOn with | h V =>
  obtain ⟨M, hM⟩ := h
  let image {B : I → Type v} [∀ i, Fintype (B i)] (T : (∀ i, B i) → K)
      (N : ∀ i, R.Leg i → B i → K) (x : ∀ i, R.Leg i) := ∑ a, T a * ∏ i, N i (x i) (a i)
  let left := fun i x a => M i x (Sum.inl a)
  let right := fun i x a => M i x (Sum.inr a)
  refine ⟨image Y.coeff left, image V.coeff right, ?_, ⟨left, fun _ => rfl⟩, ⟨right, fun _ => rfl⟩⟩
  funext x
  have hh := hM x
  change R.coeff x = ∑ a, sumCoeff Y.coeff V.coeff a * ∏ i, M i (x i) (a i) at hh
  simpa [sumCoeff, add_mul, Finset.sum_add_distrib, sum_pushCoeff_mul, image, left, right] using hh

/-- A restriction to a finite direct sum gives an ordinary sum in *any given*
representative of the target, with one local image for each source class. -/
theorem images_of_le_sum {J : Type*} [Fintype J] (R : Raw.{v} I K)
    (Y : J → TensorClass.{v} I K) (h : ofRaw R ≤ ∑ j, Y j) :
    ∃ Z : J → (∀ i, R.Leg i) → K, R.coeff = ∑ j, Z j ∧
      ∀ j, ofRaw { R with coeff := Z j } ≤ Y j := by
  have aux (s : Finset J) (x : (∀ i, R.Leg i) → K)
      (hx : ofRaw { R with coeff := x } ≤ ∑ j ∈ s, Y j) :
      ∃ Z : J → (∀ i, R.Leg i) → K, x = ∑ j ∈ s, Z j ∧
        ∀ j ∈ s, ofRaw { R with coeff := Z j } ≤ Y j := by
    induction s using Finset.induction_on generalizing x with
    | empty =>
      have hx' : ofRaw { R with coeff := x } = 0 :=
        le_antisymm (by simpa using hx) (zero_le_tensor _)
      exact ⟨0, by simpa using (ofRaw_eq_zero_iff _).mp hx', by simp⟩
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj] at hx
      obtain ⟨a, b, heq, ha, hb⟩ := split_add {R with coeff := x} _ _ hx
      obtain ⟨Z, hZ, hle⟩ := ih b hb
      refine ⟨Function.update Z j a, ?_, ?_⟩
      · rw [Finset.sum_insert hj, Function.update_self]
        rw [show ∑ l ∈ s, Function.update Z j a l = ∑ l ∈ s, Z l from
          Finset.sum_congr rfl fun l hl => Function.update_of_ne (show l ≠ j from fun h => hj (h ▸ hl)) ..]
        exact heq.trans (congrArg (a + ·) hZ)
      · intro l hl
        rcases Finset.mem_insert.mp hl with rfl | hs
        · simpa using ha
        · simpa [Function.update_of_ne (show l ≠ j from fun e => hj (e ▸ hs))] using hle l hs
  obtain ⟨Z, hsum, hle⟩ := aux Finset.univ R.coeff h
  exact ⟨Z, hsum, fun j => hle j (Finset.mem_univ _)⟩

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_ComparisonCatalyst
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Removing an additive catalyst from strict comparison

A one-unit gain in an ordered semiring can be amplified while reusing its
additive catalyst. Bounding the resulting multiplicative catalyst by a natural
number gives a uniform comparison of all positive powers.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

variable {S : Type*} [CommSemiring S] [Preorder S] [IsOrderedAddMonoid S] [IsOrderedMonoid S]

omit [IsOrderedMonoid S] in
private theorem reuse_additive_catalyst {a b w : S} (h : a + w ≤ b + w) (n : ℕ) :
    (n : S) * a + w ≤ n * b + w := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      ((n + 1 : ℕ) : S) * a + w = a + (n * a + w) := by push_cast <;> ring
      _ ≤ a + (n * b + w) := add_le_add_right ih _
      _ = n * b + (a + w) := by ring
      _ ≤ n * b + (b + w) := add_le_add_right h _
      _ = ((n + 1 : ℕ) : S) * b + w := by push_cast <;> ring

/-- A strict additive gain yields a single natural overhead for every power. -/
theorem powerComparison_of_additiveGain
    (hzero : ∀ z : S, 0 ≤ z) (hbound : ∀ z : S, ∃ n : ℕ, z ≤ (n : S))
    {x y : S} (hy : 1 ≤ y) (gain : ∃ s w : S, 1 + s * x + w ≤ s * y + w) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n → x ^ n ≤ C • y ^ n := by
  obtain ⟨s, w, hgain⟩ := gain
  obtain ⟨j, hj⟩ := hbound w
  let J : S := (j : S) + 1
  have hJ : 1 ≤ J := by
    simpa only [J, zero_add] using add_le_add_left (hzero (j : S)) 1
  have hw : w ≤ J * y := calc
    w ≤ (j : S) := hj
    _ ≤ J := by simpa only [J, add_zero] using add_le_add_right (hzero 1) (j : S)
    _ = J * 1 := (mul_one _).symm
    _ ≤ J * y := mul_le_mul_right hy J
  obtain ⟨r, hr⟩ := hbound (J * x)
  let t : S := r * s + J
  have ht : 1 ≤ t := hJ.trans (by
    simpa only [t, zero_add] using add_le_add_left (hzero ((r : S) * s)) J)
  have hxy : t * x ≤ t * y := calc
    t * x = r * s * x + J * x := by dsimp [t] <;> ring
    _ ≤ r * s * x + r := add_le_add_right hr _
    _ = r * (1 + s * x) + 0 := by ring
    _ ≤ r * (1 + s * x) + w := add_le_add_right (hzero w) _
    _ ≤ r * (s * y) + w := reuse_additive_catalyst hgain r
    _ ≤ r * (s * y) + J * y := add_le_add_right hw _
    _ = t * y := by dsimp [t] <;> ring
  have hpow (n : ℕ) : t * x ^ n ≤ t * y ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        t * x ^ (n + 1) = (t * x ^ n) * x := by rw [pow_succ, mul_assoc]
        _ ≤ (t * y ^ n) * x := mul_le_mul_left ih x
        _ = (t * x) * y ^ n := by ring
        _ ≤ (t * y) * y ^ n := mul_le_mul_left hxy _
        _ = t * y ^ (n + 1) := by ring
  obtain ⟨c, hc⟩ := hbound t
  refine ⟨c + 1, Nat.succ_pos _, fun n _ => ?_⟩
  calc
    x ^ n = 1 * x ^ n := (one_mul _).symm
    _ ≤ t * x ^ n := mul_le_mul_left ht _
    _ ≤ t * y ^ n := hpow n
    _ ≤ (c : S) * y ^ n := mul_le_mul_left hc _
    _ ≤ (c + 1) • y ^ n := by
      simpa only [succ_nsmul, nsmul_eq_mul, add_zero] using
        add_le_add_right (hzero (y ^ n)) ((c : S) * y ^ n)

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_ComparisonPreorder
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Adjoining a reversed tensor comparison

To separate `x` from `y`, impose the comparison `y ≤ x` and allow tensor
multipliers and a common direct summand. A compression of a positive natural
number in this enlarged preorder is a trade giving a scalar gain in the
original restriction order.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

variable {S : Type*} [CommSemiring S] [Preorder S]

theorem TradeLE.reversed (x y : S) : TradeLE x y y x :=
  ⟨1, 0, by simp [add_comm]⟩

variable [IsOrderedAddMonoid S]

theorem TradeLE.add {x y a b c d : S} (h : TradeLE x y a b) (g : TradeLE x y c d) :
    TradeLE x y (a + c) (b + d) := by
  obtain ⟨s, w, hs⟩ := h
  obtain ⟨t, v, ht⟩ := g
  refine ⟨s + t, w + v, ?_⟩
  calc
    _ = (a + s*x + w) + (c + t*x + v) := by ring
    _ ≤ (b + s*y + w) + (d + t*y + v) := add_le_add hs ht
    _ = _ := by ring

variable [IsOrderedMonoid S]

omit [IsOrderedAddMonoid S] in
theorem TradeLE.mul_left {x y a b : S} (z : S) (h : TradeLE x y a b) :
    TradeLE x y (z*a) (z*b) := by
  obtain ⟨s, w, hs⟩ := h
  refine ⟨z*s, z*w, ?_⟩
  calc
    _ = z * (a + s*x + w) := by ring
    _ ≤ z * (b + s*y + w) := mul_le_mul_right hs z
    _ = _ := by ring

/-- A compression in the enlarged preorder pays for all tensor powers in the
original order. -/
theorem powerComparison_of_tradeCompression (hzero : ∀ a : S, 0 ≤ a)
    (hbound : ∀ a : S, ∃ n : ℕ, a ≤ (n : S)) {x y : S} (hy : 1 ≤ y)
    {D : S} {m : ℕ} (hm : 0 < m) (h : TradeLE x y (D + m) D) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n → x ^ n ≤ C • y ^ n := by
  obtain ⟨s, w, hs⟩ := h
  have hm' : (1 : S) ≤ (m : S) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    simpa using add_le_add_left (hzero (n : S)) (1 : S)
  apply powerComparison_of_additiveGain hzero hbound hy
  refine ⟨s, D + w, ?_⟩
  calc
    _ ≤ (m : S) + s*x + (D+w) := add_le_add_left (add_le_add_left hm' _) _
    _ = D + m + s*x + w := by ring
    _ ≤ D + s*y + w := hs
    _ = _ := by ring

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_ComparisonStates
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A spectral point from absence of additive compression

We apply the compact state-space construction with a zero detector. The
resulting multiplicative state takes nonnegative real values, so it defines a
point of the normalized spectrum.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MatrixMultiplication.AuxiliarySeparation

/-- A bounded Strassen preorder which cannot absorb a positive scalar into an
additive catalyst admits a normalized monotone semiring homomorphism. -/
theorem spectralPoint_of_no_compression {S : Type*} [CommSemiring S] [Preorder S]
    (R : S → ℕ) (hzero : ∀ x : S, 0 ≤ x) (hbound : ∀ x : S, x ≤ (R x : S))
    (hadd : ∀ a b c d : S, a ≤ b → c ≤ d → a + c ≤ b + d)
    (hmul : ∀ z a b : S, a ≤ b → z * a ≤ z * b)
    (hunit : ∀ z : S, z ≠ 0 → 1 ≤ z)
    (hno : ∀ (D : S) (m : ℕ), 0 < m → ¬ D + (m : S) ≤ D) :
    (normalizedSpectrum ((· ≤ ·) : S → S → Prop)).Nonempty := by
  have hstates := normalizedStates_nonempty_of_no_catalyst R 0 0 hzero hbound hadd
    (fun D s m hm => by simpa only [Nat.cast_zero, zero_mul, add_zero] using hno D m hm)
  have hdom (z x : S) : z * x ≤ (R x : S) * z :=
    (hmul z _ _ (hbound x)).trans_eq (mul_comm _ _)
  obtain ⟨f, hf, hfbound, _⟩ :=
    exists_monotone_semiringHom_of_normalizedStates R 0 0 hunit hmul hdom (by simpa only [Nat.cast_zero] using hstates)
  refine ⟨fun x => ⟨f x, (hfbound x).1⟩, ?_⟩
  exact ⟨Subtype.ext (map_zero f), Subtype.ext (map_one f),
    fun x y => Subtype.ext (map_add f x y), fun x y => Subtype.ext (map_mul f x y),
    fun _ _ h => hf h⟩

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_ConcreteSpectrum
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The compact spectrum of actual finite-party tensors -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped NNReal

namespace SiteTensor

universe v
variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]

/-- Every normalized spectral point evaluates a nonzero tensor positively. -/
theorem spectral_value_pos
    (φ : normalizedSpectrum (S := TensorClass.{v} I K) (· ≤ ·))
    {X : TensorClass.{v} I K} (h : X ≠ 0) : 0 < φ.val X := by
  have hu := φ.property.2.2.2.2 1 X (one_le_of_ne_zero h)
  rw [φ.property.2.1] at hu
  exact zero_lt_one.trans_le hu

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_SiteTensor_ComparisonBound
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Bounding one tensor by copies of a nonzero tensor

A finite upper bound for tensor rank and a restriction to the unit from any
nonzero tensor give Strassen's boundedness condition for the restriction order.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

universe v

variable {I K : Type*} [Fintype I] [Nonempty I]

instance instIsOrderedMonoidTensorClass [CommSemiring K] : IsOrderedMonoid (TensorClass.{v} I K) where
  mul_le_mul_left _ _ h _ := mul_mono h le_rfl

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_GroundFieldComparison
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Strict spectral comparison over every field

Adjoin the comparison `y ≤ x` to the restriction order. A normalized spectral
point for the enlarged order would contradict the strict price gap. The state
existence theorem therefore supplies a compression in that order, which pays
for the tensor powers in the original order.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped NNReal

/-- Strict separation by all spectral points forces one uniform comparison for
all positive powers. Boundedness by naturals and the unit lower bound on
nonzero elements are the rank hypotheses in Strassen's restriction semiring. -/
theorem powerComparison_of_spectral_lt {S : Type*} [CommSemiring S] [Preorder S]
    [IsOrderedAddMonoid S] [IsOrderedMonoid S] (hzero : ∀ z : S, 0 ≤ z)
    (hbound : ∀ z : S, ∃ n : ℕ, z ≤ (n : S)) (hunit : ∀ z : S, z ≠ 0 → 1 ≤ z)
    {x y : S} (hy : y ≠ 0)
    (hgap : ∀ f : normalizedSpectrum ((· ≤ ·) : S → S → Prop), f.val x < f.val y) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n → x ^ n ≤ C • y ^ n := by
  classical
  by_contra hnone
  let R (a : S) : ℕ := (hbound a).choose
  have hno (D : S) (m : ℕ) (hm : 0 < m) : ¬ TradeLE x y (D + m) D :=
    fun h => hnone (powerComparison_of_tradeCompression hzero hbound (hunit y hy) hm h)
  obtain ⟨f, hf⟩ := @spectralPoint_of_no_compression S _ (tradePreorder x y) R
    (fun a => TradeLE.of_le (hzero a)) (fun a => TradeLE.of_le (hbound a).choose_spec)
    (fun _ _ _ _ h g => TradeLE.add h g) (fun z _ _ h => TradeLE.mul_left z h)
    (fun z hz => TradeLE.of_le (hunit z hz)) hno
  have point : f ∈ normalizedSpectrum ((· ≤ ·) : S → S → Prop) :=
    ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, fun a b h => hf.2.2.2.2 a b (TradeLE.of_le h)⟩
  exact (hgap ⟨f, point⟩).not_ge (hf.2.2.2.2 y x (TradeLE.reversed x y))

namespace SiteTensor

universe v
variable (I K : Type*) [Fintype I] [Nonempty I] [Field K]

/-- Strict comparison in Proposition 2.1, for local linear restriction of
actual finite tensors, over the given ground field. -/
theorem strictSpectralComparison : StrictSpectralComparison.{v} I K :=
  fun _ _ _ hy hgap => powerComparison_of_spectral_lt zero_le_tensor exists_le_natCast
    (fun _ => one_le_of_ne_zero) hy hgap

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_CrossingPacket
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_add _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_nsmul _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_single _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_unitChord _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_restricts_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofPower_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofRaw_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.coeffValue_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.contractNew_coeff_sum _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_le_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofCoeffs_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.rawWireDistance_self _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.withTrivialHom_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Straightening one packet of crossing wires

When every normalized point assigns the crossing a value at most the larger
of the two noncrossing pairings, a direct sum gives a strict comparison even
at points where the crossing saturates the four-point inequality. Expansion
of a power trades the crossing packet for two side pairings whose widths
add to the original packet width.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped BigOperators NNReal Classical
noncomputable section

namespace SiteTensor

universe v
variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]

/-- The source classes `X,A,B` may be any three nonzero tensors. For the
four marked sites they are respectively the crossing and the two side
pairings, each initially of width one. -/
theorem exists_relative_packet (X A B : TensorClass.{v} I K) (hX : X ≠ 0)
    (hA : A ≠ 0) (hB : B ≠ 0)
    (four : ∀ f : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → Prop),
      f.val X ≤ max (f.val A) (f.val B)) {σ : ℝ} (hσ : 0 < σ) :
    ∃ b : ℕ, 0 < b ∧ ∀ R : Raw.{v} I K, ofRaw R = X^b →
      ∃ L : ℕ, (L:ℝ) ≤ (2:ℝ)^(σ*b) ∧ ∃ z : Fin L → (∀ i, R.Leg i) → K,
        R.coeff = ∑ l, z l ∧ ∀ l, ∃ u v : ℕ, u + v = b ∧ ofRaw {R with coeff := z l} ≤ A^u * B^v := by
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / σ)
  have hk' : 2 < σ*k := by simpa [mul_comm] using (div_lt_iff₀ hσ).mp hk
  have hkpos : 0 < k := by
    exact_mod_cast (div_pos (by norm_num : (0:ℝ) < 2) hσ).trans hk
  have nz : A^k + B^k ≠ 0 := by
    intro h
    apply pow_ne_zero k hA
    apply le_antisymm _ (zero_le_tensor _)
    calc
      A^k ≤ A^k + B^k := by simpa using add_mono (le_refl (A^k)) (zero_le_tensor (B^k))
      _ = 0 := h
  have gap (f : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → Prop)) :
      f.val (X ^ k) < f.val (A^k + B^k) := by
    let φ := normalizedSpectrum.toRingHom f
    change φ (X^k) < φ (A^k + B^k)
    rw [map_add, map_pow, map_pow, map_pow]
    have apos : 0 < φ A := spectral_value_pos f hA
    have bpos : 0 < φ B := spectral_value_pos f hB
    rcases le_max_iff.mp (four f) with h | h
    · exact (pow_le_pow_left' h k).trans_lt (lt_add_of_pos_right _ (pow_pos bpos k))
    · exact (pow_le_pow_left' h k).trans_lt (lt_add_of_pos_left _ (pow_pos apos k))
  obtain ⟨C, hC, hp⟩ := strictSpectralComparison I K (X^k) (A^k+B^k) (pow_ne_zero k hX) nz gap
  let P := Fin C × (Fin C → Bool)
  let e := Fintype.equivFin P
  let factors (w : Fin C → Bool) (t : Fin C) := if w t then A^k else B^k
  let S (p : P) := ∏ t, factors p.2 t
  have hs : C • ((A^k + B^k)^C) = ∑ p, S p := by
    change _ = ∑ p : Fin C × (Fin C → Bool), ∏ t, if p.2 t then A^k else B^k
    rw [Fintype.sum_prod_type]
    simp_rw [← Fintype.prod_sum (fun (_ : Fin C) (b : Bool) => if b then A^k else B^k)]
    simp
  refine ⟨k*C, Nat.mul_pos hkpos hC, fun R hR => ?_⟩
  obtain ⟨z, hz, hu⟩ := images_of_le_sum R S (by rw [hR, ← hs, pow_mul]; exact hp C hC)
  have hcost : (Fintype.card P:ℝ) ≤ (2:ℝ)^(σ*((k*C:ℕ):ℝ)) := by
    have hpow : (C:ℝ) ≤ (2:ℝ)^C := by exact_mod_cast (Nat.lt_two_pow_self (n:=C)).le
    calc
      _ = C * (2:ℝ)^C := by simp [P]
      _ ≤ (2:ℝ)^C * (2:ℝ)^C := mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = (2:ℝ)^(2*(C:ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0:ℝ)<2), two_mul]
      _ ≤ _ := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        rw [Nat.cast_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hk'.le (Nat.cast_nonneg _)
  refine ⟨Fintype.card P,hcost,z ∘ e.symm, hz.trans (Fintype.sum_equiv e _ _ fun p => by simp), ?_⟩
  intro l
  let w := (e.symm l).2
  let left := (Finset.univ : Finset (Fin C)).filter (fun i => w i = true)
  let right := (Finset.univ : Finset (Fin C)).filter (fun i => ¬w i = true)
  have hc : left.card + right.card = C := by
    simpa [left, right] using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin C)))
      (fun i => w i = true)
  refine ⟨k * left.card, k * right.card, by rw [← Nat.mul_add, hc], (hu (e.symm l)).trans_eq ?_⟩
  change (∏ t, if w t then A^k else B^k) = _
  rw [Finset.prod_ite]
  simp [left, right, pow_mul]

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_SiteTensor_ExtensionPower
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Powers of placed diagonals

A diagonal whose common label consists of an `n`-tuple of symbols is a
product of `n` single-symbol diagonals, at every placement of its slots.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

variable {A I : Type} [Fintype A] [Nonempty A] [Fintype I] [Nonempty I]
variable (K : Type*) [CommSemiring K] (σ : A → I)

/-- A common label with `b ^ n` possible values yields the `n`th power of the
placed `b`-symbol diagonal. -/
theorem ofRaw_group_diagonal_fin_pow (b n : ℕ) :
    ofRaw ((Raw.diagonal A K (Fin (b ^ n))).group σ) =
      ofRaw ((Raw.diagonal A K (Fin b)).group σ) ^ n := by
  change groupMulHom σ (ofRaw (Raw.diagonal A K (Fin (b ^ n)))) =
    groupMulHom σ (ofRaw (Raw.diagonal A K (Fin b))) ^ n
  rw [ofRaw_diagonal_fin_eq_natCast, ofRaw_diagonal_fin_eq_natCast, Nat.cast_pow, map_pow]

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_SiteTensor_TreeWirePacket
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_add _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_nsmul _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_single _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_unitChord _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_restricts_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofPower_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofRaw_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.coeffValue_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.contractNew_coeff_sum _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_le_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofCoeffs_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.withTrivialHom_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Tree straightening for a packet of two crossing wires

Each wire is the two-site equality tensor grouped at its actual endpoints.
At cyclically ordered terminals `a,b,c,d` the crossing pairs `a,c` and
`b,d`. The two side matchings pair `a,b` with `c,d` and `a,d` with `b,c`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped BigOperators NNReal
noncomputable section

namespace SiteTensor

variable {I : Type} [Fintype I] [Nonempty I] (K : Type*) [Field K]

/-- A width-`m` matching has the class of `m` independent binary matchings. -/
theorem ofRaw_wireMatching_pow (i j k l : I) (m : ℕ) :
    ofRaw (wireMatching K (2 ^ m) i j k l) = ofRaw (wireMatching K 2 i j k l) ^ m := by
  simp only [wireMatching, ofRaw_mul, ofRaw_group_diagonal_fin_pow, mul_pow]

omit [Fintype I] [Nonempty I] in
private theorem grouped_bitWire_ne_zero (i j : I) :
    ((Raw.diagonal (Fin 2) K (Fin 2)).group ![i, j]).coeff ≠ 0 := by
  apply ((Raw.diagonal (Fin 2) K (Fin 2)).group_ne_zero_iff _).mpr
  intro h
  have hh := congrFun h (fun _ => (0 : Fin 2))
  change (Raw.diagonal (Fin 2) K (Fin 2)).coeff (fun _ => (0 : Fin 2)) = (0 : K) at hh
  simp [Raw.diagonal, funext_iff] at hh

private theorem ofRaw_wireMatching_ne_zero (i j k l : I) : ofRaw (wireMatching K 2 i j k l) ≠ 0 := by
  rw [wireMatching, ofRaw_mul]
  exact mul_ne_zero (fun h => grouped_bitWire_ne_zero K i j ((ofRaw_eq_zero_iff _).mp h))
    (fun h => grouped_bitWire_ne_zero K k l ((ofRaw_eq_zero_iff _).mp h))

private theorem log_wireMatching
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop)) (i j k l : I) :
    Real.logb 2 (φ.val (ofRaw (wireMatching K 2 i j k l)) : ℝ) =
      rawWireDistance φ 1 i j + rawWireDistance φ 1 k l := by
  simpa only [wireMatching, rawWireDistance, rawLogPrice, one_mul] using
    rawLogPrice_mul φ 1 _ _ (grouped_bitWire_ne_zero K i j) (grouped_bitWire_ne_zero K k l)

/-- Tree's four-point inequality on binary wire prices bounds the spectral
value of the crossing by the larger value of the two adjacent matchings. -/
theorem wireMatching_le_max_of_fourPoint
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop)) (a b c d : I)
    (four : rawWireDistance φ 1 a c + rawWireDistance φ 1 b d ≤
      max (rawWireDistance φ 1 a b + rawWireDistance φ 1 c d)
          (rawWireDistance φ 1 a d + rawWireDistance φ 1 b c)) :
    φ.val (ofRaw (wireMatching K 2 a c b d)) ≤
      max (φ.val (ofRaw (wireMatching K 2 a b c d))) (φ.val (ofRaw (wireMatching K 2 a d b c))) := by
  simp only [← log_wireMatching] at four
  have pos (i j k l : I) : 0 < (φ.val (ofRaw (wireMatching K 2 i j k l)) : ℝ) := by
    exact_mod_cast spectral_value_pos φ (ofRaw_wireMatching_ne_zero K i j k l)
  rw [le_max_iff] at four ⊢
  rcases four with h | h
  · left
    exact_mod_cast (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2)
      (pos a c b d) (pos a b c d)).mp h
  · right
    exact_mod_cast (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2)
      (pos a c b d) (pos a d b c)).mp h

/-- At any tolerance `σ > 0` some packet of crossing bits is an ordinary
sum of at most `2^(σ*m)` local linear images of adjacent matchings. In each
summand the two side widths add to the original width `m`. -/
theorem exists_tree_wire_packet (a b c d : I)
    (tree : ∀ φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop),
      rawWireDistance φ 1 a c + rawWireDistance φ 1 b d ≤
        max (rawWireDistance φ 1 a b + rawWireDistance φ 1 c d)
            (rawWireDistance φ 1 a d + rawWireDistance φ 1 b c)) {σ : ℝ} (hσ : 0 < σ) :
    HasWirePacket K a b c d σ := by
  obtain ⟨m, hm, hp⟩ := exists_relative_packet _ _ _
    (ofRaw_wireMatching_ne_zero K a c b d) (ofRaw_wireMatching_ne_zero K a b c d)
    (ofRaw_wireMatching_ne_zero K a d b c) (fun φ => wireMatching_le_max_of_fourPoint K φ a b c d
      (tree φ)) hσ
  obtain ⟨L, hL, z, hz, hrestr⟩ := hp _ (ofRaw_wireMatching_pow K a c b d m)
  refine ⟨m, hm, L, hL, z, hz, fun l => ?_⟩
  obtain ⟨u, v, huv, hr⟩ := hrestr l
  refine ⟨u, v, huv, ofRaw_le_iff.mp ?_⟩
  simpa only [ofRaw_mul, ofRaw_wireMatching_pow] using hr

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_TensorGroupCompose
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Identity and composition of tensor groupings -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor.Raw

universe u v
variable {I J : Type u} {D K : Type*} [Fintype I] [Fintype J] [Fintype D] [CommSemiring K]

/-- Each fiber of the identity has a canonical coordinate, so grouping along
the identity preserves the tensor up to mutual restriction. -/
theorem group_id_equivalent (T : Raw.{max u v} I K) : (T.group id).Equivalent T := by
  apply reindex_equivalent (X := T.group id) (Y := T) (fun i => {
    toFun := fun f => f ⟨i, rfl⟩
    invFun := fun x j => cast (congrArg T.Leg (show i = j.1 from j.2.symm)) x
    left_inv := by
      intro f
      funext ⟨j, hj⟩
      change j = i at hj
      subst j
      rfl
    right_inv := fun _ => rfl })
  intro x
  rfl

end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_ChordGraph_ChordWiring
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_le_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.withTrivialHom_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Restriction classes of chord graphs

A chord of width `m` carries `m` binary equality tensors between its
endpoints. An ordinary packet decomposition straightens two crossing chords
in the restriction order on the entire polygon.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace ChordGraph

open SiteTensor
open scoped BigOperators

variable {k : ℕ} (K : Type*) [Field K] [Nonempty (Fin k)]

/-- Every wire is a restriction of the complete two-label diagonal. -/
theorem wire_le_two (e : Chord k) : wire K e ≤ 2 := by
  let D := Raw.diagonal (Fin k) K (Fin 2)
  calc
    wire K e ≤ ofRaw (D.group id) := ofRaw_le_iff.mpr
      (Raw.group_diagonal_restricts_of_comp id ![e.1.1, e.1.2] (Fin 2))
    _ = ofRaw D := ofRaw_eq_iff.mpr D.group_id_equivalent
    _ = 2 := ofRaw_diagonal_fin_eq_natCast (Fin k) K 2

/-- The entire graph is a restriction of the diagonal on all its bit labels. -/
theorem graphClass_le (w : Widths k) :
    graphClass K w ≤ ((2 ^ total w : ℕ) : TensorClass.{0} (Fin k) K) := by
  classical
  have htotal : total w = ∑ e ∈ w.support, w e := by
    change ∑ e ∈ w.support, 1 * w e = _
    simp
  rw [Nat.cast_pow, Nat.cast_ofNat, htotal, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod' fun e _ => pow_le_pow_left' (wire_le_two K e) _

private theorem ofRaw_matching (i j s t : Fin k) (hij : i < j) (hst : s < t) (m : ℕ) :
    ofRaw (wireMatching K (2 ^ m) i j s t) =
      graphClass K (m • (unitChord (edge i j hij) + unitChord (edge s t hst))) := by
  rw [ofRaw_wireMatching_pow, graphClass_nsmul, graphClass_add, graphClass_unitChord,
    graphClass_unitChord]
  rfl

variable {a b c d : Fin k}

/-- The packet witness gives a direct-sum upper bound for a crossing packet.
Each leaf has the same total width and is a product of the two side matchings. -/
theorem chord_packet_of_wire_packet (hab : a < b) (hbc : b < c) (hcd : c < d) {σ : ℝ}
    (packet : HasWirePacket K a b c d σ) :
    ∃ m : ℕ, 0 < m ∧ ∃ L : ℕ, (L : ℝ) ≤ (2 : ℝ) ^ (σ * m) ∧
      ∃ u v : Fin L → ℕ, (∀ l, u l + v l = m) ∧
        graphClass K (m • crossing hab hbc hcd) ≤
          ∑ l, graphClass K (u l • parallel hab hbc hcd + v l • nested hab hbc hcd) := by
  classical
  obtain ⟨m, hm, L, hL, z, hz, hr⟩ := packet
  choose u v huv hrestr using hr
  let R := wireMatching K (2 ^ m) a c b d
  have hsum : ofRaw R ≤ ∑ l, ofRaw ({R with coeff := z l} : Raw (Fin k) K) := by
    change ofCoeffs R.coeff ≤ ∑ l, ofCoeffs (z l)
    rw [show R.coeff = ∑ l, z l from hz]
    exact ordinary_sum_le z
  refine ⟨m, hm, L, hL, u, v, huv, ?_⟩
  calc
    _ = ofRaw R := (ofRaw_matching K a c b d (hab.trans hbc) (hbc.trans hcd) m).symm
    _ ≤ _ := hsum
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro l _
      exact (ofRaw_le_iff.mpr (hrestr l)).trans_eq (by
        rw [ofRaw_mul, ofRaw_matching K a b c d hab hcd,
          ofRaw_matching K a d b c (hab.trans (hbc.trans hcd)) hbc, graphClass_add]
        rfl)

end ChordGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_SiteTensor_TreeFourPoint
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The four-point condition for finite wire prices

A violation at a normalized point persists in its geodesic spectral
realization. Curvature then produces a spectral Euclidean plane.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace SiteTensor

variable {K : Type*} [Field K] {I : Type} [Fintype I] [Nonempty I]

/-- On the tree side, the sum on the two crossing pairs is at most the
larger of the sums on the two side matchings. -/
theorem rawWireDistance_fourPoint_of_tree (tree : ¬ HasNonTreeWireMetric K)
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop)) (a b c d : I) :
    rawWireDistance φ 1 a c + rawWireDistance φ 1 b d ≤
      max (rawWireDistance φ 1 a b + rawWireDistance φ 1 c d)
          (rawWireDistance φ 1 a d + rawWireDistance φ 1 b c) := by
  apply le_of_not_gt
  intro h
  apply tree
  refine ⟨I, inferInstance, inferInstance, φ, a, c, b, d, ?_⟩
  simpa only [rawWireDistance_symm φ 1 c b] using h

/-- Over a field admitting no spectral Euclidean plane, the binary wire
distances of each finite normalized point satisfy the tree four-point inequality. -/
theorem rawWireDistance_fourPoint_of_no_plane
    (noPlane : ¬ Nonempty (SpectralPlacementPrices K (EuclideanSpace ℝ (Fin 2))))
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop)) (a b c d : I) :
    rawWireDistance φ 1 a c + rawWireDistance φ 1 b d ≤
      max (rawWireDistance φ 1 a b + rawWireDistance φ 1 c d)
          (rawWireDistance φ 1 a d + rawWireDistance φ 1 b c) := by
  exact rawWireDistance_fourPoint_of_tree
    (fun h ↦ noPlane ⟨(exists_jointly_convex_spectral_plane_q683 h).choose⟩) φ a b c d

/-- Absence of a spectral plane gives ordinary tree straightening of a packet
of parallel crossing bits, at every positive tolerance. -/
theorem exists_wire_packet_of_no_plane
    (noPlane : ¬ Nonempty (SpectralPlacementPrices K (EuclideanSpace ℝ (Fin 2))))
    (a b c d : I) {σ : ℝ} (hσ : 0 < σ) : HasWirePacket K a b c d σ :=
  exists_tree_wire_packet K a b c d
    (fun φ ↦ rawWireDistance_fourPoint_of_no_plane noPlane φ a b c d) hσ

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_StraighteningCount
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Counting leaves in the straightening procedure

Replacing one packet of `m` bits branches at most `2^(σm)` times and lowers
the integral potential by at least `m` along every branch. The actual packet
width and the children can depend on the current graph. A terminal expansion
costs a fixed factor for the bounded-width wires that still cross.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical
noncomputable section

section

/-- Iterate direct-sum comparisons, with bounds on the number of sources and
on each source's incident widths. `bounded y x` records the latter condition,
and `good` is the noncrossing predicate. -/
theorem straightening_count_of_steps {S R : Type*} [AddCommMonoid R] [Preorder R]
    [IsOrderedAddMonoid R] (tensor : S → R) (potential : S → ℕ)
    (good : S → Prop) (bounded : S → S → Prop)
    (trans : ∀ {u v w}, bounded u v → bounded v w → bounded u w) {σ D : ℝ} (hσ : 0 ≤ σ)
    (step : ∀ x : S,
      (∃ (L : ℕ) (terms : Fin L → S), (L:ℝ) ≤ (2:ℝ)^D ∧
        (∀ i, good (terms i) ∧ bounded (terms i) x) ∧ tensor x ≤ ∑ i, tensor (terms i)) ∨
      (∃ m : ℕ, 0 < m ∧ ∃ (L : ℕ) (terms : Fin L → S), (L:ℝ) ≤ (2:ℝ)^(σ*m) ∧
        (∀ i, potential (terms i) + m ≤ potential x ∧ bounded (terms i) x) ∧
        tensor x ≤ ∑ i, tensor (terms i))) (x : S) :
    ∃ (L : ℕ) (terms : Fin L → S), (L:ℝ) ≤ (2:ℝ)^(σ * potential x + D) ∧
      (∀ i, good (terms i) ∧ bounded (terms i) x) ∧ tensor x ≤ ∑ i, tensor (terms i) := by
  induction h : potential x using Nat.strong_induction_on generalizing x with
  | h d ih =>
    rcases step x with ⟨L,t,hL,ht,hs⟩ | ⟨m, hm, L, t, hL, ht, hs⟩
    · refine ⟨L, t, hL.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_), ht, hs⟩
      linarith only [mul_nonneg hσ (Nat.cast_nonneg (α := ℝ) d)]
    · have smaller (i : Fin L) : potential (t i) < d := by
        have := (ht i).1
        omega
      choose size leaf hcount hleaf hcomp using fun i => ih _ (smaller i) _ rfl
      let P := (i : Fin L) × Fin (size i)
      let fam (p : P) := leaf p.1 p.2
      let e := Fintype.equivFin P
      let b := (2:ℝ)^(σ * ((d:ℝ)-m) + D)
      have hb (i : Fin L) : (size i : ℝ) ≤ b := by
        apply (hcount i).trans
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        apply add_le_add_left
        apply mul_le_mul_of_nonneg_left _ hσ
        have hpm : potential (t i) + m ≤ d := (ht i).1.trans_eq h
        have hh : (potential (t i):ℝ) + m ≤ d := by exact_mod_cast hpm
        linarith
      refine ⟨Fintype.card P, fam ∘ e.symm, ?_, fun i => ⟨(hleaf _ _).1,
        trans (hleaf _ _).2 (ht _).2⟩, ?_⟩
      · calc
          (Fintype.card P:ℝ) = ∑ i, (size i : ℝ) := by simp [P]
          _ ≤ ∑ _i : Fin L, b := Finset.sum_le_sum fun i _ => hb i
          _ = L*b := by simp
          _ ≤ (2:ℝ)^(σ*m)*b := mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg (by norm_num) _)
          _ = _ := by
            dsimp [b]
            rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
            congr 1
            ring
      · calc
          tensor x ≤ ∑ i, tensor (t i) := hs
          _ ≤ ∑ i, ∑ j, tensor (leaf i j) := Finset.sum_le_sum fun i _ => hcomp i
          _ = ∑ p : P, tensor (fam p) := (Fintype.sum_sigma (fun p : P => tensor (fam p))).symm
          _ = _ := Fintype.sum_equiv e _ _ fun p => by simp

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_ChordGraph_ChordStraightening
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Straightening a graph of wires in cyclic order

Choose a packet width for each of the finitely many alternating quadruples.
While two crossing chords carry a packet, straighten it. The sum of the two
cyclic arc lengths' products, weighted by the bit widths, drops by at least
the packet width in each branch. Expanding the bounded-width remainder
costs a constant depending only on the number of sites and the tolerance.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped BigOperators Classical
noncomputable section

namespace ChordGraph

open SiteTensor

variable {k : ℕ} {K : Type*} [Field K] [Nonempty (Fin k)]

/-- The direct-sum class comparison for an arbitrary integer-width wiring.
The exponent has the specified slope for *every* graph, with an additive
constant independent of its widths. -/
theorem straighten_classes (hpacket : ∀ (q : Quad k) (σ : ℝ), 0 < σ →
      HasWirePacket K q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 σ)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℕ, ∀ g : Widths k, ∃ (L : ℕ) (terms : Fin L → Widths k),
      (L:ℝ) ≤ (2:ℝ)^(η * total g + C) ∧
      (∀ l, Noncrossing (terms l) ∧ ∀ i, load i (terms l) ≤ load i g) ∧
      graphClass K g ≤ ∑ l, graphClass K (terms l) := by
  classical
  let M : ℕ := k*k+1
  let σ := η / M
  have hM : (0:ℝ) < (M:ℝ) := by dsimp [M] <;> positivity
  have hσ : 0 < σ := div_pos hη hM
  choose m hm L hL u v huv hcomp using fun q : Quad k =>
    chord_packet_of_wire_packet K q.property.1 q.property.2.1 q.property.2.2 (hpacket q σ hσ)
  let B := ∑ q, m q
  let C := Fintype.card (Chord k) * B
  refine ⟨C, fun g => ?_⟩
  let bounded (y x : Widths k) := ∀ i, load i y ≤ load i x
  have expand (x : Widths k) :
      (∃ (L : ℕ) (t : Fin L → Widths k), (L:ℝ) ≤ (2:ℝ)^(C:ℝ) ∧
        (∀ j, Noncrossing (t j) ∧ bounded (t j) x) ∧ graphClass K x ≤ ∑ i, graphClass K (t i)) ∨
      (∃ d : ℕ, 0 < d ∧ ∃ (L : ℕ) (t : Fin L → Widths k), (L:ℝ) ≤ (2:ℝ)^(σ*d) ∧
        (∀ j, potential (t j) + d ≤ potential x ∧ bounded (t j) x) ∧
        graphClass K x ≤ ∑ i, graphClass K (t i)) := by
    by_cases done : ∀ {a b c d : Fin k} (hab : a < b) (hbc : b < c) (hcd : c < d),
        ¬(B ≤ x (edge a c (hab.trans hbc)) ∧ B ≤ x (edge b d (hbc.trans hcd)))
    · left
      obtain ⟨s,b,hx,hsmall,hgood,hload⟩ := split_of_no_large_crossing x B done
      refine ⟨2^total s, fun _ => b, ?_, fun _ => ⟨hgood, hload⟩, ?_⟩
      · rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
        exact pow_le_pow_right₀ (by norm_num) hsmall
      · rw [hx, graphClass_add]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
          Nat.cast_ofNat]
        apply mul_mono _ le_rfl
        simpa using graphClass_le K s
    · right
      push Not at done
      obtain ⟨a,b,c,d,hab,hbc,hcd,hac,hbd⟩ := done
      let q : Quad k := ⟨(a,b,c,d),hab,hbc,hcd⟩
      have hwidth : m q ≤ B := Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ q)
      obtain ⟨r, hr⟩ := exists_peel_crossing x hab hbc hcd (m q)
        (hwidth.trans hac) (hwidth.trans hbd)
      let child (j : Fin (L q)) := r + (u q j • parallel hab hbc hcd + v q j • nested hab hbc hcd)
      refine ⟨m q, hm q, L q, child, hL q, fun j => ⟨?_, ?_⟩, ?_⟩
      · have hu := Nat.mul_le_mul_left (u q j) (potential_parallel_lt_crossing hab hbc hcd)
        have hv := Nat.mul_le_mul_left (v q j) (potential_nested_lt_crossing hab hbc hcd)
        rw [hr]
        simp only [child, map_add, map_nsmul, nsmul_eq_mul]
        rw [← huv q j]
        nlinarith only [hu,hv]
      · intro i
        rw [hr]
        simp only [child, map_add, map_nsmul, nsmul_eq_mul, load_parallel_eq_crossing,
          load_nested_eq_crossing, ← huv q j]
        simp [add_mul]
      · rw [hr, graphClass_add]
        calc
          _ ≤ graphClass K r * ∑ j, graphClass K
              (u q j • parallel hab hbc hcd + v q j • nested hab hbc hcd) :=
            mul_mono le_rfl (hcomp q)
          _ = _ := by simp [Finset.mul_sum, child]
  obtain ⟨n, terms, hn, hgood, hc⟩ := straightening_count_of_steps (graphClass K) potential
    Noncrossing bounded (fun h g i => (h i).trans (g i)) hσ.le expand g
  refine ⟨n, terms, hn.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_), hgood, hc⟩
  apply add_le_add_left
  calc
    σ * (potential g : ℝ) ≤ σ * ((M:ℝ) * (total g:ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ hσ.le
      exact_mod_cast (potential_le_total g).trans (Nat.mul_le_mul_right (total g) (by dsimp [M]; omega))
    _ = _ := by dsimp [σ]; field_simp

/-- Apply the local restricting maps to obtain the actual ordinary coefficient
sum in any given representative. No local coordinate outside the polygon
may be changed jointly with another site. -/
theorem straighten_in_format (hpacket : ∀ (q : Quad k) (σ : ℝ), 0 < σ →
      HasWirePacket K q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 σ)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℕ, ∀ (g : Widths k) (R : Raw.{0} (Fin k) K), ofRaw R = graphClass K g →
      ∃ (L : ℕ) (terms : Fin L → Widths k) (z : Fin L → (∀ i, R.Leg i) → K),
        (L:ℝ) ≤ (2:ℝ)^(η * total g + C) ∧ R.coeff = ∑ l, z l ∧
        ∀ l, Noncrossing (terms l) ∧ (∀ i, load i (terms l) ≤ load i g) ∧
          ofRaw {R with coeff := z l} ≤ graphClass K (terms l) := by
  obtain ⟨C, hC⟩ := straighten_classes hpacket hη
  refine ⟨C, fun g R hR => ?_⟩
  obtain ⟨L, terms, hL, hterms, hsum⟩ := hC g
  obtain ⟨z, hz, hle⟩ := images_of_le_sum R _ (hR.le.trans hsum)
  exact ⟨L, terms, z, hL, hz, fun l => ⟨(hterms l).1, (hterms l).2, hle l⟩⟩

/-- Tree-side straightening over the ground field, stated with the actual
ordinary sum in the chosen local coordinate spaces. -/
theorem straighten_of_no_plane
    (noPlane : ¬ Nonempty (SpectralPlacementPrices K (EuclideanSpace ℝ (Fin 2)))) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℕ, ∀ (g : Widths k) (R : Raw.{0} (Fin k) K), ofRaw R = graphClass K g →
      ∃ (L : ℕ) (terms : Fin L → Widths k) (z : Fin L → (∀ i, R.Leg i) → K),
        (L:ℝ) ≤ (2:ℝ)^(η * total g + C) ∧ R.coeff = ∑ l, z l ∧
        ∀ l, Noncrossing (terms l) ∧ (∀ i, load i (terms l) ≤ load i g) ∧
          ofRaw {R with coeff := z l} ≤ graphClass K (terms l) :=
  straighten_in_format (fun q _ hσ =>
    exists_wire_packet_of_no_plane noPlane q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 hσ) hη

end ChordGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PlanarPatch_PlanarPatchPruneAlgebra
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Contractions of one- and two-input tables

These identities implement pruning a labelled tree by summing a constant branch and
absorbing linear maps into a neighbouring vertex. All dimensions may vary independently.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

variable {K : Type*} [CommSemiring K] {q i j k l p : ℕ}

theorem linEval_comp (M : LinTable K q i) (N : LinTable K i j) (v : Fin j → K) :
    linEval (linComp M N) v = linEval M (linEval N v) := by
  funext o
  simp only [linEval, linComp, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem triEval_leftScalar (B : TriTable K q i j) (v : Fin i → K) (w : Fin j → K) :
    linEval (triLeftScalar B v) w = triEval B v w := by
  funext o
  simp only [linEval, triLeftScalar, triEval, Finset.sum_mul]
  exact Finset.sum_comm

theorem triEval_rightScalar (B : TriTable K q i j) (v : Fin i → K) (w : Fin j → K) :
    linEval (triRightScalar B w) v = triEval B v w := by
  funext o
  simp only [linEval, triRightScalar, triEval, Finset.sum_mul, mul_right_comm]

theorem triEval_precomp (B : TriTable K q i j) (M : LinTable K i k) (N : LinTable K j l)
    (v : Fin k → K) (w : Fin l → K) :
    triEval (triPrecomp B M N) v w = triEval B (linEval M v) (linEval N w) := by
  funext o
  simp only [triEval, triPrecomp, linEval, Finset.sum_mul, Finset.mul_sum]
  let coeff (ab : Fin k × Fin l) (cd : Fin i × Fin j) :=
    B o cd.1 cd.2 * M cd.1 ab.1 * N cd.2 ab.2 * v ab.1 * w ab.2
  calc
    _ = ∑ ab, ∑ cd, coeff ab cd := by simp only [Fintype.sum_prod_type, coeff]
    _ = ∑ cd, ∑ ab, coeff ab cd := Finset.sum_comm
    _ = _ := by
      simp only [Fintype.sum_prod_type, coeff]
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.sum_comm]
      simp only [mul_comm, mul_left_comm]

theorem triEval_postcomp (M : LinTable K p q) (B : TriTable K q i j)
    (v : Fin i → K) (w : Fin j → K) :
    triEval (triPostcomp M B) v w = linEval M (triEval B v w) := by
  funext o
  simp only [triEval, triPostcomp, linEval, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  let coeff (ab : Fin i × Fin j) (t : Fin q) := M o t * (B t ab.1 ab.2 * (v ab.1 * w ab.2))
  calc
    _ = ∑ ab, ∑ t, coeff ab t := by simp only [Fintype.sum_prod_type, coeff]
    _ = ∑ t, ∑ ab, coeff ab t := Finset.sum_comm
    _ = _ := by simp only [Fintype.sum_prod_type, coeff]

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PlanarPatch_PlanarPatchPrune
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.instFintypeEntry _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.bounded_map _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchAt_leftRole _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchAt_rightRole _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchAt_rootRole _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchRoleEquiv_leftRole _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchRoleEquiv_rightRole _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchRoleEquiv_rootRole _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchRoleEquiv_symm_left _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchRoleEquiv_symm_right _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchRoleEquiv_symm_root _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.labels_map _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.leafPaths_length _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.leftRole_val _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.left_mem_branchAddresses _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.nil_mem_branchAddresses _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.owner_openChildEnd _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.owner_openOutputEnd _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.position_openChildEnd _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.position_openOutputEnd _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.rightRole_val _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.right_mem_branchAddresses _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.rootRole_val _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.stubNames_input _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.stubNames_output _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.vertices_map _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.stubEquiv_symm_input _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.stubEquiv_symm_output
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Trivalent pruning of ordered patch tensor trees

Rooting at a distinguished boundary stub orders the children at each vertex.
A scalar subtree can be summed out. A unary table can be composed with the
adjacent table. The surviving branches retain their left-to-right boundary
labels, with one trivalent vertex for each binary branch.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

variable {V K : Type*} [CommSemiring K] {d : V → ℕ}

namespace TrivalentTree

omit [CommSemiring K] in
theorem vertices_add_one_eq_length {q : ℕ} (t : TrivalentTree K d q) :
    t.vertices + 1 = t.labels.length := by
  induction t with
  | port v => rfl
  | branch B t u ht hu => simp only [vertices, labels, List.length_append]; omega

end TrivalentTree

namespace Pruned

theorem labels_post {q i : ℕ} (M : LinTable K q i) (t : Pruned K d i) :
    (post M t).labels = t.labels := by cases t <;> rfl

theorem labels_fuse {q i j : ℕ} (B : TriTable K q i j) (t : Pruned K d i) (u : Pruned K d j) :
    (fuse B t u).labels = t.labels ++ u.labels := by
  cases t <;> cases u <;> simp [fuse, labels, TrivalentTree.labels]

theorem eval_post {q i : ℕ} (x : ∀ v, Fin (d v)) (M : LinTable K q i) (t : Pruned K d i) :
    (post M t).eval x = linEval M (t.eval x) := by
  cases t <;> simp [post, eval, linEval_comp]

theorem eval_fuse {q i j : ℕ} (x : ∀ v, Fin (d v)) (B : TriTable K q i j)
    (t : Pruned K d i) (u : Pruned K d j) :
    (fuse B t u).eval x = triEval B (t.eval x) (u.eval x) := by
  cases t <;> cases u <;> simp [fuse, eval, TrivalentTree.eval, linEval_comp,
    linEval_id, triEval_leftScalar, triEval_rightScalar, triEval_precomp]

theorem bounded_post {q i m : ℕ} (M : LinTable K q i) (t : Pruned K d i) :
    t.Bounded m → (post M t).Bounded m := by cases t <;> exact id

theorem bounded_fuse {q i j m : ℕ} (B : TriTable K q i j) (t : Pruned K d i) (u : Pruned K d j)
    (hq : q ≤ m) : t.Bounded m → u.Bounded m → (fuse B t u).Bounded m := by
  cases t <;> cases u <;> simp [fuse, Bounded, TrivalentTree.Bounded, hq]
  exact And.intro

end Pruned

namespace OrderedTensorTree

theorem labels_prune {q : ℕ} (t : OrderedTensorTree K d q) : (prune t).labels = t.labels := by
  induction t with
  | scalar | stub => rfl
  | unary _ _ ih => exact (Pruned.labels_post ..).trans ih
  | branch _ _ _ ih jh => exact (Pruned.labels_fuse ..).trans (congrArg₂ _ ih jh)

theorem eval_prune {q : ℕ} (t : OrderedTensorTree K d q) (x : ∀ v, Fin (d v)) :
    (prune t).eval x = t.eval x := by
  induction t with
  | scalar | stub => rfl
  | unary _ _ ih => exact (Pruned.eval_post ..).trans (congrArg _ ih)
  | branch _ _ _ ih jh => exact (Pruned.eval_fuse ..).trans (congrArg₂ _ ih jh)

theorem bounded_prune {q m : ℕ} (t : OrderedTensorTree K d q) (h : t.Bounded m) :
    (prune t).Bounded m := by
  induction t with
  | scalar => trivial
  | stub v M => exact h.2
  | unary M t ih => exact Pruned.bounded_post _ _ (ih h.2)
  | branch B t u ih jh => exact Pruned.bounded_fuse _ _ _ h.1 (ih h.2.1) (jh h.2.2)

omit [CommSemiring K] in
theorem root_bounded {q m : ℕ} (t : OrderedTensorTree K d q) (h : t.Bounded m) : q ≤ m := by
  cases t with
  | scalar => exact h
  | _ => exact h.1

end OrderedTensorTree
end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PlanarPatch_PlanarPatchEntries
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.bounded_map _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchAt_leftRole _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchAt_rightRole _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchAt_rootRole _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchRoleEquiv_leftRole _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchRoleEquiv_rightRole _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchRoleEquiv_rootRole _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchRoleEquiv_symm_left _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchRoleEquiv_symm_right _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchRoleEquiv_symm_root _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.labels_map _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.leafPaths_length _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.leftRole_val _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.left_mem_branchAddresses _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.nil_mem_branchAddresses _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.owner_openChildEnd _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.owner_openOutputEnd _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.position_openChildEnd _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.position_openOutputEnd _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.rightRole_val _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.right_mem_branchAddresses _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.rootRole_val _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.stubNames_input _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.stubNames_output _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.vertices_map _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.stubEquiv_symm_input _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.stubEquiv_symm_output
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The table entries of a trivalent patch

Each entry has an address identifying its vertex and the values at the three
incident ports. A common dimension bound gives at most its cube per vertex.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

variable {V K : Type*} {d : V → ℕ}

namespace TrivalentTree

theorem output_bounded {q D : ℕ} (t : TrivalentTree K d q) (h : t.Bounded D) : q ≤ D := by
  cases t with
  | port => exact h
  | branch => exact h.1

/-- A uniform cost estimate for enumerating all entries is cubic in the
maximum bond dimension, irrespective of the shape of the tree. -/
theorem card_entry_le {q D : ℕ} (t : TrivalentTree K d q) (h : t.Bounded D) :
    Fintype.card t.Entry ≤ t.vertices * D ^ 3 := by
  induction t with
  | port =>
    change @Fintype.card Empty _ ≤ 0 * D ^ 3
    rw [Fintype.card_of_isEmpty, Nat.zero_mul]
  | @branch q i j B t u ih jh =>
    obtain ⟨hq, ht, hu⟩ := h
    have hroot := Nat.mul_le_mul hq (Nat.mul_le_mul (t.output_bounded ht) (u.output_bounded hu))
    change Fintype.card ((Fin q × Fin i × Fin j) ⊕ (t.Entry ⊕ u.Entry)) ≤ _
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, vertices, Nat.add_mul,
      one_mul]
    have hc : q * (i * j) ≤ D ^ 3 := by simpa [pow_succ, Nat.mul_assoc] using hroot
    have hl := ih ht
    have hr := jh hu
    omega

end TrivalentTree

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_FormalCircuit
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.RationalProgram.value_ofDivisionFree
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Formal polynomial semantics for division-free arithmetic circuits

Registers in the repository's straight-line programs can be interpreted in the
polynomial ring on the inputs. This distinguishes formal identities over a finite
field from equality of polynomial functions on its rational points.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic MvPolynomial
open scoped BigOperators

noncomputable section

variable {F I : Type*} [Field F]

theorem registerPolynomial_compile (e : Expression F I) :
    registerPolynomial e.compile.program e.compile.output = expressionPolynomial e := by
  induction e <;> simp_all [Expression.compile, expressionPolynomial, gatePolynomial,
    registerPolynomial_append_old, registerPolynomial_append_new]

private theorem registerPolynomial_compileFinFamily (n : ℕ) (f : Fin n → Expression F I)
    (i : Fin n) :
    registerPolynomial (Expression.compileFinFamily n f).program
      ((Expression.compileFinFamily n f).output i) = expressionPolynomial (f i) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [Expression.compileFinFamily, registerPolynomial_append_old, registerPolynomial_compile]
    · simp [Expression.compileFinFamily, registerPolynomial_append_new, ih]

theorem registerPolynomial_compileFamily {O : Type*} [Fintype O]
    (f : O → Expression F I) (i : O) :
    registerPolynomial (Expression.compileFamily f).program ((Expression.compileFamily f).output i)
      = expressionPolynomial (f i) := by
  simp [Expression.compileFamily, registerPolynomial_compileFinFamily]

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PlanarPatch_PlanarPatchFormula
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Formula sizes for contractions in a tree patch

The weight of a division-free expression is its number of arithmetic gates plus one.
Weights add under binary gates. This gives one bound for all the contractions
that eliminate scalar branches and absorb matrices at adjacent vertices.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace PlanarPatch

open Arithmetic MvPolynomial

variable {F I : Type*} [Field F]

namespace HasFormula

theorem mono {a b : ℕ} {p : MvPolynomial I F} (hp : HasFormula a p) (h : a ≤ b) :
    HasFormula b p := by
  obtain ⟨e, he, hc⟩ := hp
  exact ⟨e, he, hc.trans h⟩

theorem const (c : F) : HasFormula 1 (C c : MvPolynomial I F) :=
  ⟨.constant c, rfl, le_rfl⟩

theorem input (i : I) : HasFormula 1 (X i : MvPolynomial I F) :=
  ⟨.input i, rfl, le_rfl⟩

theorem add {a b : ℕ} {p r : MvPolynomial I F} (hp : HasFormula a p) (hr : HasFormula b r) :
    HasFormula (a + b) (p + r) := by
  obtain ⟨e, rfl, hc⟩ := hp
  obtain ⟨f, rfl, hd⟩ := hr
  exact ⟨.add e f, rfl, by simp only [Expression.cost]; omega⟩

theorem mul {a b : ℕ} {p r : MvPolynomial I F} (hp : HasFormula a p) (hr : HasFormula b r) :
    HasFormula (a + b) (p * r) := by
  obtain ⟨e, rfl, hc⟩ := hp
  obtain ⟨f, rfl, hd⟩ := hr
  exact ⟨.mul e f, rfl, by simp only [Expression.cost]; omega⟩

theorem finSum {n W : ℕ} {p : Fin n → MvPolynomial I F} (hW : 1 ≤ W)
    (hp : ∀ a, HasFormula W (p a)) : HasFormula ((n + 1) * W) (∑ a, p a) := by
  induction n with
  | zero =>
    simpa using (const (I := I) (0 : F)).mono hW
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    exact ((hp 0).add (ih (fun a ↦ hp a.succ))).mono (by rw [Nat.succ_mul (n + 1) W, Nat.add_comm])

end HasFormula

variable {C D q i j k l p : ℕ}

private theorem oneSum {n : ℕ} {f : Fin n → MvPolynomial I F} (hC : 1 ≤ C) (hn : n ≤ D)
    (hf : ∀ a, HasFormula (4 * C) (f a)) :
    HasFormula (4 * (D + 1)^2 * C) (∑ a, f a) := by
  apply (HasFormula.finSum (by omega) hf).mono
  calc
    (n + 1) * (4 * C) ≤ (D + 1) * (4 * C) := by gcongr
    _ ≤ (D + 1) * (4 * C) * (D + 1) := Nat.le_mul_of_pos_right _ (by omega)
    _ = _ := by ring

private theorem twoSum {n m : ℕ} {f : Fin n → Fin m → MvPolynomial I F}
    (hC : 1 ≤ C) (hn : n ≤ D) (hm : m ≤ D) (hf : ∀ a b, HasFormula (4 * C) (f a b)) :
    HasFormula (4 * (D + 1)^2 * C) (∑ a, ∑ b, f a b) := by
  have hp : 0 < (m + 1) * (4 * C) := Nat.mul_pos (by omega) (by omega)
  apply (HasFormula.finSum hp fun a ↦ HasFormula.finSum (by omega) (hf a)).mono
  calc
    (n + 1) * ((m + 1) * (4 * C)) ≤ (D + 1) * ((D + 1) * (4 * C)) := by gcongr
    _ = _ := by ring

theorem hasFormula_linId (q : ℕ) (o a : Fin q) :
    HasFormula 1 (linId (K := MvPolynomial I F) q o a) := by
  by_cases h : a = o
  · simpa [linId, h] using (HasFormula.const (I := I) (1 : F))
  · simpa [linId, h] using (HasFormula.const (I := I) (0 : F))

theorem hasFormula_linEval {M : LinTable (MvPolynomial I F) q i} {v : Fin i → MvPolynomial I F}
    (hC : 1 ≤ C) (hi : i ≤ D) (hM : ∀ o a, HasFormula C (M o a))
    (hv : ∀ a, HasFormula C (v a)) (o : Fin q) :
    HasFormula (4 * (D + 1)^2 * C) (linEval M v o) :=
  oneSum hC hi fun a ↦ ((hM o a).mul (hv a)).mono (by omega)

theorem hasFormula_linComp {M : LinTable (MvPolynomial I F) q i}
    {N : LinTable (MvPolynomial I F) i j} (hC : 1 ≤ C) (hi : i ≤ D)
    (hM : ∀ o a, HasFormula C (M o a)) (hN : ∀ a b, HasFormula C (N a b))
    (o : Fin q) (b : Fin j) : HasFormula (4 * (D + 1)^2 * C) (linComp M N o b) :=
  oneSum hC hi fun a ↦ ((hM o a).mul (hN a b)).mono (by omega)

theorem hasFormula_triLeftScalar {B : TriTable (MvPolynomial I F) q i j}
    {v : Fin i → MvPolynomial I F} (hC : 1 ≤ C) (hi : i ≤ D)
    (hB : ∀ o a b, HasFormula C (B o a b)) (hv : ∀ a, HasFormula C (v a)) (o : Fin q)
    (b : Fin j) : HasFormula (4 * (D + 1)^2 * C) (triLeftScalar B v o b) :=
  oneSum hC hi fun a ↦ ((hB o a b).mul (hv a)).mono (by omega)

theorem hasFormula_triRightScalar {B : TriTable (MvPolynomial I F) q i j}
    {w : Fin j → MvPolynomial I F} (hC : 1 ≤ C) (hj : j ≤ D)
    (hB : ∀ o a b, HasFormula C (B o a b)) (hw : ∀ b, HasFormula C (w b)) (o : Fin q)
    (a : Fin i) : HasFormula (4 * (D + 1)^2 * C) (triRightScalar B w o a) :=
  oneSum hC hj fun b ↦ ((hB o a b).mul (hw b)).mono (by omega)

theorem hasFormula_triEval {B : TriTable (MvPolynomial I F) q i j}
    {v : Fin i → MvPolynomial I F} {w : Fin j → MvPolynomial I F}
    (hC : 1 ≤ C) (hi : i ≤ D) (hj : j ≤ D)
    (hB : ∀ o a b, HasFormula C (B o a b)) (hv : ∀ a, HasFormula C (v a))
    (hw : ∀ b, HasFormula C (w b)) (o : Fin q) :
    HasFormula (4 * (D + 1)^2 * C) (triEval B v w o) :=
  twoSum hC hi hj fun a b ↦ (((hB o a b).mul (hv a)).mul (hw b)).mono (by omega)

theorem hasFormula_triPrecomp {B : TriTable (MvPolynomial I F) q i j}
    {M : LinTable (MvPolynomial I F) i k} {N : LinTable (MvPolynomial I F) j l}
    (hC : 1 ≤ C) (hi : i ≤ D) (hj : j ≤ D) (hB : ∀ o a b, HasFormula C (B o a b))
    (hM : ∀ a s, HasFormula C (M a s)) (hN : ∀ b t, HasFormula C (N b t))
    (o : Fin q) (s : Fin k) (t : Fin l) :
    HasFormula (4 * (D + 1)^2 * C) (triPrecomp B M N o s t) :=
  twoSum hC hi hj fun a b ↦ (((hB o a b).mul (hM a s)).mul (hN b t)).mono (by omega)

theorem hasFormula_triPostcomp {M : LinTable (MvPolynomial I F) p q}
    {B : TriTable (MvPolynomial I F) q i j} (hC : 1 ≤ C) (hq : q ≤ D)
    (hM : ∀ o t, HasFormula C (M o t)) (hB : ∀ t a b, HasFormula C (B t a b))
    (o : Fin p) (a : Fin i) (b : Fin j) :
    HasFormula (4 * (D + 1)^2 * C) (triPostcomp M B o a b) :=
  oneSum hC hq fun t ↦ ((hM o t).mul (hB t a b)).mono (by omega)

end PlanarPatch

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PlanarPatch_PlanarPatchPruneCost
attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.CornerTable.sideTree_eval _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.CornerTable.sideTree_labels _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.bounded_map _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchAt_leftRole _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchAt_rightRole _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchAt_rootRole _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchRoleEquiv_leftRole _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchRoleEquiv_rightRole _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchRoleEquiv_rootRole _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchRoleEquiv_symm_left _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchRoleEquiv_symm_right _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchRoleEquiv_symm_root _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.labels_map _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.leafPaths_length _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.leftRole_val _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.left_mem_branchAddresses _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.nil_mem_branchAddresses _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.owner_openChildEnd _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.owner_openOutputEnd _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.position_openChildEnd _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.position_openOutputEnd _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.rightRole_val _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.right_mem_branchAddresses _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.rootRole_val _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.stubNames_input _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.stubNames_output _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.vertices_map _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.stubEquiv_symm_input _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.stubEquiv_symm_output
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Gate cost of pruning a tree of patch tables

We run the scalar, unary, and trivalent pruning operations on formal polynomials
in the original patch entries. Each level performs at most two successive finite
contractions. The resulting expressions compile to one division-free program,
with an output register for every table entry of the pruned tree.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace PlanarPatch

open Arithmetic
noncomputable section

variable {F I V : Type*} [Field F] {d : V → ℕ}

private theorem branch_formulaBound {q i j C : ℕ} {B : TriTable (Poly (I := I) (F := F)) q i j}
    {t : TrivalentTree _ d i} {u : TrivalentTree _ d j} :
    (TrivalentTree.branch B t u).FormulaBound C ↔
      (∀ o a b, HasFormula C (B o a b)) ∧ t.FormulaBound C ∧ u.FormulaBound C := by
  constructor
  · intro h
    exact ⟨fun o a b ↦ h (Sum.inl (o,a,b)),
      fun e ↦ h (Sum.inr (Sum.inl e)), fun e ↦ h (Sum.inr (Sum.inr e))⟩
  · rintro ⟨h, ht, hu⟩ (⟨o,a,b⟩ | (e | e))
    · exact h o a b
    · exact ht e
    · exact hu e

private theorem TrivalentTree.FormulaBound.mono {q a b : ℕ} {t : TrivalentTree (MvPolynomial I F) d q}
    (h : t.FormulaBound a) (hab : a ≤ b) : t.FormulaBound b := fun e ↦ (h e).mono hab

private theorem Pruned.FormulaBound.mono {q a b : ℕ} {t : Pruned (MvPolynomial I F) d q}
    (h : t.FormulaBound a) (hab : a ≤ b) : t.FormulaBound b := by
  cases t with
  | scalar => exact fun o ↦ (h o).mono hab
  | tree => exact ⟨fun o i ↦ (h.1 o i).mono hab, h.2.mono hab⟩

private theorem le_factor_mul (D C : ℕ) : C ≤ contractionFactor D * C := by
  apply Nat.le_mul_of_pos_left
  unfold contractionFactor
  positivity

private theorem Pruned.formulaBound_post {q i C D : ℕ} {M : LinTable (MvPolynomial I F) q i}
    {t : Pruned _ d i} (hC : 1 ≤ C) (hi : i ≤ D) (hM : ∀ o a, HasFormula C (M o a))
    (ht : t.FormulaBound C) : (post M t).FormulaBound (contractionFactor D * C) := by
  cases t with
  | scalar v => exact fun o ↦ hasFormula_linEval hC hi hM ht o
  | tree N t =>
    exact ⟨fun o a ↦ hasFormula_linComp hC hi hM ht.1 o a, ht.2.mono (le_factor_mul ..)⟩

private theorem Pruned.formulaBound_fuse {q i j C D : ℕ} {B : TriTable (MvPolynomial I F) q i j}
    {t : Pruned _ d i} {u : Pruned _ d j} (hC : 1 ≤ C) (hi : i ≤ D) (hj : j ≤ D)
    (hB : ∀ o a b, HasFormula C (B o a b)) (ht : t.FormulaBound C) (hu : u.FormulaBound C) :
    (fuse B t u).FormulaBound (contractionFactor D * (contractionFactor D * C)) := by
  have h₁ := le_factor_mul D C
  have h₂ := le_factor_mul D (contractionFactor D * C)
  cases t with
  | scalar v =>
    cases u with
    | scalar w => exact fun o ↦ (hasFormula_triEval hC hi hj hB ht hu o).mono h₂
    | tree N u =>
      exact ⟨fun o a ↦ hasFormula_linComp (hC.trans h₁) hj
        (fun o b ↦ hasFormula_triLeftScalar hC hi hB ht o b)
        (fun c a ↦ (hu.1 c a).mono h₁) o a, hu.2.mono (h₁.trans h₂)⟩
  | tree M t =>
    cases u with
    | scalar w =>
      exact ⟨fun o a ↦ hasFormula_linComp (hC.trans h₁) hi
        (fun o a ↦ hasFormula_triRightScalar hC hj hB hu o a)
        (fun c a ↦ (ht.1 c a).mono h₁) o a, ht.2.mono (h₁.trans h₂)⟩
    | tree N u =>
      exact ⟨fun o a ↦ (hasFormula_linId q o a).mono (hC.trans (h₁.trans h₂)),
        branch_formulaBound.mpr ⟨fun o a b ↦ (hasFormula_triPrecomp hC hi hj hB ht.1 hu.1 o a b).mono h₂,
          ht.2.mono (h₁.trans h₂), hu.2.mono (h₁.trans h₂)⟩⟩

private theorem budget_mono (D C : ℕ) {h k : ℕ} (hh : h ≤ k) : budget D C h ≤ budget D C k := by
  apply Nat.mul_le_mul_right
  exact Nat.pow_le_pow_right (by unfold contractionFactor; positivity) (Nat.mul_le_mul_left 2 hh)

private theorem budget_base (D C h : ℕ) : C ≤ budget D C h := by
  simpa [budget] using budget_mono D C (Nat.zero_le h)

private theorem budget_succ (D C h : ℕ) :
    budget D C (h+1) = contractionFactor D * (contractionFactor D * budget D C h) := by
  simp only [budget, Nat.mul_add, Nat.mul_one, pow_add]
  ring

private theorem OrderedTensorTree.formulaBound_prune {q D C : ℕ}
    (t : OrderedTensorTree (MvPolynomial I F) d q)
    (hC : 1 ≤ C) (hb : t.Bounded D) (ht : t.FormulaBound C) :
    t.prune.FormulaBound (budget D C t.height) := by
  induction t with
  | scalar => simpa [height, budget, prune, Pruned.FormulaBound, FormulaBound] using ht
  | stub v M =>
    simp only [height, budget, Nat.mul_zero, pow_zero, one_mul, prune]
    exact ⟨ht, fun e ↦ Empty.elim e⟩
  | unary M t ih =>
    rw [height, budget_succ, prune]
    have h₀ := budget_base D C t.height
    exact (Pruned.formulaBound_post (hC.trans h₀) (root_bounded t hb.2)
      (fun o a ↦ (ht.1 o a).mono h₀) (ih hb.2 ht.2)).mono (le_factor_mul ..)
  | branch B t u ih jh =>
    rw [height, budget_succ, prune]
    have h₀ := budget_base D C (max t.height u.height)
    exact Pruned.formulaBound_fuse (hC.trans h₀) (root_bounded t hb.2.1) (root_bounded u hb.2.2)
      (fun o a b ↦ (ht.1 o a b).mono h₀)
      ((ih hb.2.1 ht.2.1).mono (budget_mono D C (le_max_left ..)))
      ((jh hb.2.2 ht.2.2).mono (budget_mono D C (le_max_right ..)))

/-- Pruning preserves the contraction as a formal polynomial in the patch inputs.
Every coefficient in the resulting tree admits an expression of bounded weight. -/
theorem OrderedTensorTree.trivalent_pruning_formulaBound {q D C : ℕ}
    (t : OrderedTensorTree (MvPolynomial I F) d q)
    (hC : 1 ≤ C) (hb : t.Bounded D) (ht : t.FormulaBound C) (hports : 2 ≤ t.labels.length) :
    ∃ (u : TrivalentTree (MvPolynomial I F) d q), u.labels = t.labels ∧ u.Bounded D ∧
      u.vertices + 2 = t.labels.length + 1 ∧ (∀ x, u.eval x = t.eval x) ∧
      u.FormulaBound (contractionFactor D ^ (2*t.height+1) * C) := by
  have hl := t.labels_prune
  have he := t.eval_prune
  have hdim := t.bounded_prune hb
  have hc := t.formulaBound_prune hC hb ht
  cases hp : t.prune with
  | scalar v =>
    rw [hp] at hl
    change [] = t.labels at hl
    simp [← hl] at hports
  | tree M u =>
    rw [hp] at hl hdim hc
    cases u with
    | port v =>
      change [v] = t.labels at hl
      simp [← hl] at hports
    | branch B l r =>
      let u := TrivalentTree.branch (triPostcomp M B) l r
      have hlu : u.labels = t.labels := hl
      have hdu : u.Bounded D := ⟨t.root_bounded hb, hdim.2⟩
      refine ⟨u, hlu, hdu, ?_, ?_, ?_⟩
      · have hh := u.vertices_add_one_eq_length
        rw [hlu] at hh
        omega
      · intro x
        specialize he x
        rw [hp] at he
        exact (triEval_postcomp M B _ _).trans he
      · have h₀ := hC.trans (budget_base D C t.height)
        obtain ⟨hB, hL, hR⟩ := branch_formulaBound.mp hc.2
        have hu : u.FormulaBound (contractionFactor D * budget D C t.height) :=
          branch_formulaBound.mpr ⟨fun o a b ↦ hasFormula_triPostcomp h₀ hdim.1 hc.1 hB o a b,
            hL.mono (le_factor_mul ..), hR.mono (le_factor_mul ..)⟩

        convert hu using 1
        all_goals try with_reducible_and_instances rfl
        simp only [budget, pow_succ]
        ring

end
end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PlanarPatch_PlanarPatchTriangleTable
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The trivalent table of a polygon triangle -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped BigOperators Classical
namespace PlanarPatch

variable {K : Type*} [CommSemiring K]

/-- Summing the two child side indices leaves exactly the single sum over
the third corner, with multiplicity one. -/
theorem contract_triangleTable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (e : A → C → K) (f : A → B → K) (g : B → C → K) (a : A) (c : C) :
    (∑ q : A × B, ∑ r : B × C, triangleTable e (a,c) q r * f q.1 q.2 * g r.1 r.2) =
      e a c * ∑ b : B, f a b * g b c := by
  simp only [Fintype.sum_prod_type, triangleTable]
  simp [ite_and, ite_mul, mul_assoc, Finset.mul_sum]

end PlanarPatch

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PlanarPatch_PlanarPatchTriangulation
attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Completing noncrossing wires to a triangulation

A triangulation rooted at the closing polygon side splits a vertex interval
at a third corner. The maximal neighbour of the left endpoint determines a
split such that every prescribed chord belongs to one of the two intervals.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

open Finset

namespace Triangulation

theorem bounds_of_mem_edges {lo hi a b : ℕ} (T : Triangulation lo hi)
    (h : (a,b) ∈ T.edges) : lo ≤ a ∧ a < b ∧ b ≤ hi := by
  induction T with
  | side lo =>
    obtain ⟨rfl,rfl⟩ := side_hasEdge.mp h
    omega
  | split hl hr l r ihl ihr =>
    rcases split_hasEdge.mp h with ⟨rfl,rfl⟩ | hx | hx
    · omega
    · obtain ⟨_,_,_⟩ := ihl hx
      omega
    · obtain ⟨_,_,_⟩ := ihr hx
      omega

/-- The two recursive edge sets are disjoint, so each prescribed wire has
a unique node to which its equality test can be assigned. -/
theorem disjoint_branches {lo mid hi : ℕ} (l : Triangulation lo mid) (r : Triangulation mid hi) :
    Disjoint l.edges r.edges := by
  apply disjoint_left.mpr
  rintro ⟨a,b⟩ hl hr
  have := l.bounds_of_mem_edges hl
  have := r.bounds_of_mem_edges hr
  omega

end Triangulation

/-- Every set of noncrossing sorted chords in an interval is contained in
a rooted triangulation on that same vertex order. -/
theorem exists_triangulation (W : ℕ → ℕ → Prop)
    (hW : ∀ a b c d, W a c → W b d → a<b → b < c → c<d → False)
    (lo hi : ℕ) (h : lo < hi) :
    ∃ T : Triangulation lo hi, ∀ a b, lo ≤ a → a < b → b ≤ hi → W a b → T.HasEdge a b := by
  classical
  by_cases he : hi = lo+1
  · subst hi
    refine ⟨.side lo, fun a b ha hab hb _ ↦ Triangulation.side_hasEdge.mpr ?_⟩
    omega
  let S := (range hi).filter (fun v ↦ lo < v ∧ (v=lo+1 ∨ W lo v))
  have hs : lo+1 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega), by simp⟩
  let m := S.max' ⟨_,hs⟩
  obtain ⟨hmt, hlm, hmW⟩ := mem_filter.mp (S.max'_mem ⟨_,hs⟩)
  have hml : lo < m := hlm
  have hmr : m < hi := mem_range.mp hmt
  obtain ⟨l,hl⟩ := exists_triangulation W hW lo m hml
  obtain ⟨r,hr⟩ := exists_triangulation W hW m hi hmr
  refine ⟨.split hml hmr l r, fun a b ha hab hb hw ↦ Triangulation.split_hasEdge.mpr ?_⟩
  by_cases he : a=lo ∧ b=hi
  · exact Or.inl he
  by_cases hb' : b ≤ m
  · exact Or.inr (Or.inl (hl _ _ ha hab hb' hw))
  by_cases ha' : m ≤ a
  · exact Or.inr (Or.inr (hr _ _ ha' hab hb hw))
  exfalso
  by_cases hal : a=lo
  · subst a
    apply hb'
    apply S.le_max'
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), hab, Or.inr hw⟩
  · change m = lo+1 ∨ W lo m at hmW
    rcases hmW with he | hmW
    · omega
    · exact hW lo a m b hmW hw (by omega) (by omega) (by omega)
termination_by hi-lo
decreasing_by
  · change m - lo < hi - lo
    omega
  · change hi - m < hi - lo
    omega

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PlanarPatch_PlanarPatchGluing
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Contracting tables across the dual tree of a triangulated patch

Each internal separator transmits the states at its two endpoints. The
trivalent triangle table enforces equality of the shared states. Contracting
the whole tree amounts to summing once over the state at each polygon vertex.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped BigOperators Classical
namespace PlanarPatch

variable {K : Type*} [CommSemiring K]

namespace Triangulation

variable {l h : ℕ}

private theorem eval_sum (T : Triangulation l h) (S : ℕ → Type*) [∀i, Fintype (S i)]
    (U : ∀i,S i → K) (E : ∀i j,S i → S j → K) (x : S l) (y : S h) :
    T.eval S U E x y = ∑ a : Interior S l h, T.summand S U E x y a := by
  induction T with
  | side i =>
    have : IsEmpty (Set.Ioo i (i+1)) := ⟨fun p ↦ by have := p.property; rcases this with ⟨_,_⟩; omega⟩
    simp [eval, summand, Interior]
  | @split i m j h₁ h₂ L R il ir =>
    rw [eval]
    simp_rw [il, ir, Finset.sum_mul, Finset.mul_sum]
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    symm
    exact Fintype.sum_equiv ((splitInterior S h₁ h₂).trans (Equiv.prodAssoc _ _ _).symm) _ _
      (fun _ ↦ rfl)

/-- With all corner states fixed, the triangle product contains each non-root
vertex table and each triangulation edge test exactly once. -/
private theorem summand_global (T : Triangulation l h) (S : ℕ → Type*) (U : ∀i,S i → K)
    (E : ∀i j,S i → S j → K) (s : ∀i,S i) :
    T.summand S U E (s l) (s h) (fun i ↦ s i.val) =
      (∏ i ∈ Finset.Ico l h, U i (s i)) * ∏ e ∈ T.edges, E e.1 e.2 (s e.1) (s e.2) := by
  induction T with
  | side i => simp [summand, edges, mul_comm]
  | @split i m j h₁ h₂ L R il ir =>
    change E i j (s i) (s j) * (L.summand S U E (s i) (s m) (fun v ↦ s v.val) *
      R.summand S U E (s m) (s j) (fun v ↦ s v.val)) = _
    rw [il, ir, edges]
    have hn : (i,j) ∉ L.edges ∪ R.edges := by
      intro he
      rcases Finset.mem_union.mp he with he | he
      · have := L.bounds_of_mem_edges he
        omega
      · have := R.bounds_of_mem_edges he
        omega
    rw [Finset.prod_insert hn, Finset.prod_union (L.disjoint_branches R),
      ← Finset.Ico_union_Ico_eq_Ico h₁.le h₂.le,
      Finset.prod_union (by apply Finset.disjoint_left.mpr; simp [Finset.mem_Ico]; omega)]
    ring


theorem polygonState_fin {S : ℕ → Type*} [∀i,Nonempty (S i)] {h : ℕ}
    (a : (i : Fin (h+1)) → S i.val) (i : Fin (h+1)) : polygonState a i.val = a i := by
  simp [polygonState, i.isLt]

/-- Closing the root edge and summing over the separator indices gives the
sum over independent corner states with one vertex table and one edge check
per polygon vertex and triangulation edge, respectively. -/
theorem eval_closed {n : ℕ} (T : Triangulation 0 n) (hn : 0 < n)
    (S : ℕ → Type*) [∀i,Fintype (S i)] [∀i,Nonempty (S i)]
    (U : ∀i,S i → K) (E : ∀i j,S i → S j → K) :
    (∑ x : S 0, ∑ y : S n, U n y * T.eval S U E x y) =
      ∑ a : (i : Fin (n+1)) → S i.val, (∏ i : Fin (n+1), U i.val (a i)) *
        ∏ e ∈ T.edges, E e.1 e.2 (polygonState a e.1) (polygonState a e.2) := by
  simp_rw [eval_sum, Finset.mul_sum]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  symm
  apply Fintype.sum_equiv (polygonSplit S n hn)
  intro a
  let s := polygonState a
  have hv (i : Fin (n+1)) : s i.val = a i := polygonState_fin a i
  change _ = U n (a (Fin.last n)) *
    T.summand S U E (a 0) (a (Fin.last n)) (fun i ↦ a ⟨i.val, _⟩)
  rw [← hv (Fin.last n), ← hv 0]
  have hs : (fun i : Set.Ioo 0 n ↦ a ⟨i.val, by have := i.property.2; omega⟩) =
      (fun i : Set.Ioo 0 n ↦ s i.val) := funext fun _ ↦ (hv _).symm
  rw [hs]
  simp only [Fin.val_zero, Fin.val_last]
  rw [T.summand_global S U E s, Nat.Ico_zero_eq_range]
  simp_rw [← hv]
  rw [Fin.prod_univ_eq_prod_range (fun i ↦ U i (s i)) (n+1), Finset.prod_range_succ]
  change _ = U n (s n) * ((∏ i ∈ Finset.range n, U i (s i)) * _)
  ring

end Triangulation
end PlanarPatch

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PlanarPatch_PlanarPatchTreeTables
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Pairing the state channels of a triangulated patch -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace PlanarPatch

open scoped BigOperators

variable {K : Type*} [CommSemiring K]

/-- Contracting the two child channels sums exactly once over the middle state. -/
theorem triEval_pairingTable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (E : A → C → K) (V : A → B → K) (W : B → C → K) (u : Fin (Fintype.card (A × C))) :
    triEval (pairingTable B E) (fun v ↦ V (statePair A B v).1 (statePair A B v).2)
      (fun w ↦ W (statePair B C w).1 (statePair B C w).2) u =
      E (statePair A C u).1 (statePair A C u).2 *
        ∑ z : B, V (statePair A C u).1 z * W z (statePair A C u).2 := by
  rw [← contract_triangleTable E V W]
  unfold triEval pairingTable
  apply Fintype.sum_equiv (statePair A B)
  intro v
  apply Fintype.sum_equiv (statePair B C)
  intro w
  rfl

end PlanarPatch

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PlanarPatch_PlanarPatchTree
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Ordered tensor trees from a patch triangulation

Each vertex table is assigned to its outgoing side. The leaf on that side
exposes a physical port when the table has a free index. A triangle joins
its two child messages by matching the three pairs of corner states.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace PlanarPatch

variable {K V : Type*} [CommSemiring K] {d : V → ℕ}

namespace CornerTable

theorem sideTree_bounded {A B : Type*} [Fintype A] [Fintype B]
    (U : CornerTable K d A) (e : A → B → K) {m : ℕ} (hq : Fintype.card (A × B) ≤ m)
    (hd : ∀ v, U.label = some v → d v ≤ m) : (U.sideTree e).Bounded m := by
  cases U with
  | scalar => exact hq
  | stub v f => exact ⟨hq, hd v rfl⟩

end CornerTable

namespace Triangulation

variable {l h : ℕ}

theorem orderedTree_eval (T : Triangulation l h) (S : ℕ → Type*) [∀ i, Fintype (S i)]
    (U : ∀ i, CornerTable K d (S i)) (E : ∀ i j, S i → S j → K)
    (x : ∀ v, Fin (d v)) (k : Fin (Fintype.card (S l × S h))) :
    (T.orderedTree S U E).eval x k = T.eval S (fun i ↦ (U i).value x) E
      (statePair (S l) (S h) k).1 (statePair (S l) (S h) k).2 := by
  induction T with
  | side i => exact (U i).sideTree_eval _ _ _
  | split hl hr L R il ir =>
    simp only [orderedTree, OrderedTensorTree.eval]
    rw [funext il, funext ir]
    exact triEval_pairingTable _ _ _ k

/-- The leaves retain the cyclic order, starting after the distinguished root stub. -/
theorem orderedTree_labels (T : Triangulation l h) (S : ℕ → Type*) [∀ i, Fintype (S i)]
    (U : ∀ i, CornerTable K d (S i)) (E : ∀ i j, S i → S j → K) :
    (T.orderedTree S U E).labels =
      (List.range' l (h-l)).filterMap (fun i ↦ (U i).label) := by
  induction T with
  | side i =>
    simp only [orderedTree, CornerTable.sideTree_labels, Nat.add_sub_cancel_left, List.range'_succ,
      List.range'_zero, List.filterMap_cons, List.filterMap_nil]
    cases (U i).label <;> rfl
  | @split i m j hl hr L R il ir =>
    rw [orderedTree, OrderedTensorTree.labels, il, ir, ← List.filterMap_append]
    have hlist := @List.range'_append i (m-i) (j-m) 1
    rw [one_mul, show i+(m-i)=m by omega, show m-i+(j-m)=j-i by omega] at hlist
    rw [hlist]

/-- Only polygon-side pairs and the existing stub dimensions occur as channel dimensions. -/
theorem orderedTree_bounded (T : Triangulation l h) (S : ℕ → Type*) [∀ i, Fintype (S i)]
    (U : ∀ i, CornerTable K d (S i)) (E : ∀ i j, S i → S j → K) {m : ℕ}
    (hp : ∀ a b, (a,b) ∈ T.edges → Fintype.card (S a × S b) ≤ m)
    (hd : ∀ i v, l ≤ i → i < h → (U i).label = some v → d v ≤ m) :
    (T.orderedTree S U E).Bounded m := by
  induction T with
  | side i => exact (U i).sideTree_bounded _ (hp _ _ (root_mem _)) (fun v ↦ hd i v le_rfl (by omega))
  | split hl hr L R il ir =>
    refine ⟨hp _ _ (root_mem _), il ?_ ?_, ir ?_ ?_⟩
    · exact fun a b he ↦ hp a b (split_hasEdge.mpr (Or.inr (Or.inl he)))
    · exact fun i v h₁ h₂ ↦ hd i v h₁ (h₂.trans hr)
    · exact fun a b he ↦ hp a b (split_hasEdge.mpr (Or.inr (Or.inr he)))
    · exact fun i v h₁ h₂ ↦ hd i v (hl.le.trans h₁) h₂

end Triangulation
end PlanarPatch

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PlanarPatch_PlanarPatchTreeRoot
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Closing and pruning a planar patch at its distinguished boundary stub

The root sums both endpoint states of the triangulation. Its boundary tensor
acts on the final state and exposes the distinguished stub as the free output.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PlanarPatch.Triangulation

open scoped BigOperators

variable {K V : Type*} [CommSemiring K] {d : V → ℕ} {lo hi q : ℕ}
    (T : Triangulation lo hi) (S : ℕ → Type*) [∀ i, Fintype (S i)]
    (U : ∀ i, CornerTable K d (S i)) (E : ∀ i j, S i → S j → K)
    (A : Fin q → S hi → K)

/-- The root edge sums each pair of endpoint states once. -/
theorem rootedTree_eval (x : ∀ v, Fin (d v)) (c : Fin q) :
    (T.rootedTree S U E A).eval x c =
      ∑ p : S lo × S hi, A c p.2 * T.eval S (fun i ↦ (U i).value x) E p.1 p.2 := by
  unfold rootedTree OrderedTensorTree.eval linEval
  apply Fintype.sum_equiv (statePair (S lo) (S hi))
  intro k
  rw [orderedTree_eval]

/-- A triangulation message uses the corner tables on its half-open interval. -/
private theorem eval_congr_corners (T : Triangulation lo hi) (S : ℕ → Type*) [∀ i, Fintype (S i)]
    {U W : ∀ i, S i → K} (E : ∀ i j, S i → S j → K)
    (h : ∀ i, lo ≤ i → i < hi → U i = W i) : T.eval S U E = T.eval S W E := by
  induction T with
  | side i => simp [eval, h i le_rfl (by omega)]
  | @split a b c hab hbc L R il ir =>
    rw [eval, eval, il (fun i ha hb ↦ h i ha (hb.trans hbc)),
      ir (fun i hb hc ↦ h i (hab.le.trans hb) hc)]

/-- If the corner weights include the distinguished end table, the root
value is the state sum with each corner weight and each edge test once. -/
theorem rootedTree_eval_partition {n : ℕ} (T : Triangulation 0 n) (hn : 0 < n)
    (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]
    (U : ∀ i, CornerTable K d (S i)) (E : ∀ i j, S i → S j → K)
    (A : Fin q → S n → K) (x : ∀ v, Fin (d v)) (c : Fin q)
    (W : ∀ i, S i → K) (hW : ∀ i, i < n → (U i).value x = W i)
    (hA : A c = W n) :
    (T.rootedTree S U E A).eval x c =
      ∑ a : (i : Fin (n+1)) → S i.val, (∏ i : Fin (n+1), W i.val (a i)) *
        ∏ e ∈ T.edges, E e.1 e.2 (polygonState a e.1) (polygonState a e.2) := by
  rw [T.rootedTree_eval, T.eval_congr_corners S E (fun i _ hi ↦ hW i hi),
    hA, Fintype.sum_prod_type]
  exact T.eval_closed hn S W E

end PlanarPatch.Triangulation

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PlanarPatch_PlanarPatchRootCost
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.CornerTable.label_transpose _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.CornerTable.value_transpose _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closedCorners_inl _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closedCorners_inr
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Arithmetic input cost and height of a rooted triangulation

A boundary side multiplies one scalar edge check by one corner entry. A triangle
uses that scalar check whenever its three endpoint pairs agree, and zero otherwise.
The number of polygon sides bounds the height after adding the closing root.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace PlanarPatch

variable {F I V : Type*} [Field F] {d : V → ℕ}

namespace CornerTable

theorem sideTree_formulaBound {A B : Type*} [Fintype A] [Fintype B] {C : ℕ}
    (U : CornerTable (MvPolynomial I F) d A) (E : A → B → MvPolynomial I F)
    (hU : U.FormulaBound C) (hE : ∀ a b, HasFormula 1 (E a b)) :
    (U.sideTree E).FormulaBound (C+1) := by
  cases U with
  | scalar f =>
    intro k
    exact ((hE _ _).mul (hU _)).mono (by omega)
  | stub v f =>
    intro k c
    exact ((hE _ _).mul (hU _ c)).mono (by omega)

end CornerTable

namespace Triangulation

variable {lo hi q C : ℕ} (T : Triangulation lo hi) (S : ℕ → Type*) [∀ i, Fintype (S i)]

theorem orderedTree_height_lt {K : Type*} [CommSemiring K] (U : ∀ i, CornerTable K d (S i))
    (E : ∀ i j, S i → S j → K) : (T.orderedTree S U E).height < hi-lo := by
  induction T with
  | side i =>
    cases h : U i <;> simp [orderedTree, h, CornerTable.sideTree, OrderedTensorTree.height]
  | split hl hr L R il ir =>
    simp only [orderedTree, OrderedTensorTree.height]
    omega

theorem rootedTree_height_le {K : Type*} [CommSemiring K] (U : ∀ i, CornerTable K d (S i))
    (E : ∀ i j, S i → S j → K) (A : Fin q → S hi → K) :
    (T.rootedTree S U E A).height ≤ hi-lo :=
  T.orderedTree_height_lt S U E

variable (U : ∀ i, CornerTable (MvPolynomial I F) d (S i))
    (E : ∀ i j, S i → S j → MvPolynomial I F)

theorem orderedTree_formulaBound
    (hU : ∀ i, lo ≤ i → i < hi → (U i).FormulaBound C)
    (hE : ∀ i j, (i,j) ∈ T.edges → ∀ a b, HasFormula 1 (E i j a b)) :
    (T.orderedTree S U E).FormulaBound (C+1) := by
  induction T with
  | side i =>
    exact (U i).sideTree_formulaBound _ (hU i le_rfl (by omega)) (hE i (i+1) (root_mem _))
  | @split i m j hl hr L R il ir =>
    refine ⟨?_, il (fun a ha hb ↦ hU a ha (hb.trans hr)) ?_,
      ir (fun a ha hb ↦ hU a (hl.le.trans ha) hb) ?_⟩
    · intro a b c
      unfold pairingTable triangleTable
      split
      · exact (hE i j (root_mem _) _ _).mono (by omega)
      · simpa using (HasFormula.const (I := I) (0 : F)).mono (Nat.succ_le_succ (Nat.zero_le C))
    · exact fun a b he ↦ hE a b (split_hasEdge.mpr (Or.inr (Or.inl he)))
    · exact fun a b he ↦ hE a b (split_hasEdge.mpr (Or.inr (Or.inr he)))

theorem rootedTree_formulaBound (A : Fin q → S hi → MvPolynomial I F)
    (hU : ∀ i, lo ≤ i → i < hi → (U i).FormulaBound C)
    (hE : ∀ i j, (i,j) ∈ T.edges → ∀ a b, HasFormula 1 (E i j a b))
    (hA : ∀ o a, HasFormula C (A o a)) : (T.rootedTree S U E A).FormulaBound (C+1) :=
  ⟨fun o k ↦ (hA o (statePair (S lo) (S hi) k).2).mono (Nat.le_succ _), T.orderedTree_formulaBound S U E hU hE⟩

end Triangulation
end PlanarPatch

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortWiring
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.RootedMap.instFinite
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.slotFace_none _root_.OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.slotFace_port _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.canonicalParent_root _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.otherEnd_reversePort _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.read_internal_owner _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.slotEquiv_internal_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.slotEquiv_stub_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.singleNumbering_stub _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.Rotation.picture_vertex _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.Rotation.vertexCycle_port _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.assembleNumbering_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.occurrenceGraph_vertex _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.vertex_exterior _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.vertex_internal _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closeStubs_vertex_inl _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closedCorners_inl _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closedCorners_inr _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.component_vertex_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.portStep_missing _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.portStep_port
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Contracting the wiring tensor against vertex tables

Writing the state of each vertex independently turns the edge identifications
into a tensor coefficient. After a local restriction of this tensor, the
original tables can be multiplied by the transposes of the restricting
matrices. The entries may lie in any commutative algebra over the field
of the restricting matrices.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical
noncomputable section

section

namespace PortGraph

variable {V E : Type*} (G : PortGraph V E) (A : E → Type*) {K : Type*} [CommSemiring K]

/-- An independent tuple of local states either fails an edge check, or
comes from exactly one global edge assignment. -/
theorem contraction_eq_wiring [Fintype V] [Fintype E] [∀ e, Fintype (A e)]
    (U : (v : V) → G.State A v → K) :
    G.contraction U = ∑ x, G.wiring A x * ∏ v, U v (x v) := by
  unfold contraction
  apply Fintype.sum_of_injective (G.atVertex (A := A))
  · exact Function.LeftInverse.injective (g := fun z e => z (G.tail e) ⟨(e,false),rfl⟩)
      (fun _ => rfl)
  · intro x hx
    have bad : ¬∀ e : E, x (G.tail e) ⟨(e,false),rfl⟩ = x (G.head e) ⟨(e,true),rfl⟩ := by
      intro h
      apply hx
      refine ⟨fun e => x (G.tail e) ⟨(e,false),rfl⟩, ?_⟩
      funext v p
      obtain ⟨⟨e,b⟩,hv⟩ := p
      subst v
      cases b with
      | false => rfl
      | true => exact h e
    simp [wiring, bad]
  · intro a
    simp [wiring, atVertex]

end PortGraph

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_BoundedPatchReplacementMaps
attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform straightening maps for a bounded patch

The field matrices in a straightening identity are chosen before the entries of the
patch are supplied. Transposing a matrix into a corner table preserves its physical
label. The entries after transposition are linear formulas in the original entries.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators

section

open SiteTensor

/-- Apply given local matrices by transposition at the table pairing. -/
theorem tablePairing_transpose {V F R : Type*} [Fintype V] [CommSemiring F] [CommSemiring R]
    (h : F →+* R) {A B : V → Type*} [∀ v, Fintype (A v)] [∀ v, Fintype (B v)]
    (Y : (∀ v, B v) → F) (X : (∀ v, A v) → F) (M : ∀ v, B v → A v → F)
    (hM : ∀ x, Y x = ∑ a, X a * ∏ i, M i (x i) (a i)) (U : ∀ v, B v → R) :
    tablePairing h Y U = tablePairing h X (fun v a => ∑ b, h (M v b a) * U v b) := by
  simp only [tablePairing, hM, map_sum, map_mul, map_prod, Finset.sum_mul, Fintype.prod_sum,
    Finset.prod_mul_distrib, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem tablePairing_sum {V T F R : Type*} [Fintype V] [Fintype T] [CommSemiring F] [CommSemiring R]
    (h : F →+* R) {A : V → Type*} [∀ v, Fintype (A v)] (z : T → (∀ v, A v) → F)
    (U : ∀ v, A v → R) : tablePairing h (∑ t, z t) U = ∑ t, tablePairing h (z t) U := by
  simp only [tablePairing, Finset.sum_apply, map_sum, Finset.sum_mul]
  exact Finset.sum_comm

namespace ChordGraph

/-- A common choice of maps for every specialization of the corner tables. The constant
in the term count is uniform over all polygon sizes up to `5*K`. -/
theorem bounded_patch_maps {F : Type*} [Field F]
    (noPlane : ¬ Nonempty (SpectralPlacementPrices F (EuclideanSpace ℝ (Fin 2))))
    (K : ℕ) (hK : 0 < K) :
    ∃ c : ℕ, ∀ (n : ℕ), n+1 ≤ 5*K → ∀ (w : ℕ) (g : Widths (n+1)), total g ≤ 4*K*w →
      ∀ (R : Raw.{0} (Fin (n+1)) F), ofRaw R = graphClass F g →
      ∀ S : Widths (n+1) → Raw.{0} (Fin (n+1)) F, (∀ a, ofRaw (S a) = graphClass F a) →
      ∃ (L : ℕ) (t : Fin L → Widths (n+1))
        (M : ∀ j i, R.Leg i → (S (t j)).Leg i → F),
        L ≤ 2^(w+c) ∧ (∀ j, Noncrossing (t j) ∧ ∀ i, load i (t j) ≤ load i g) ∧
        ∀ x, R.coeff x = ∑ j, ∑ a, (S (t j)).coeff a * ∏ i, M j i (x i) (a i) := by
  let η := 1 / (4 * (K : ℝ))
  have hη : 0 < η := by dsimp [η] <;> positivity
  choose C hC using fun n : ℕ => straighten_of_no_plane (k := n+1) noPlane hη
  let c := ∑ n ∈ Finset.range (5*K), C n
  refine ⟨c, fun n hn w g hg R hR S hS => ?_⟩
  obtain ⟨L,t,z,hL,hz,ht⟩ := hC n g R hR
  have hres (j : Fin L) : Crossing.IsRestriction (z j) (S (t j)).coeff := by
    apply (ofRaw_le_iff (X := {R with coeff := z j}) (Y := S (t j))).mp
    rw [hS]
    exact (ht j).2.2
  choose M hM using hres
  refine ⟨L,t,M,?_,fun j => ⟨(ht j).1,(ht j).2.1⟩,fun x => ?_⟩
  · have hC' : C n ≤ c := Finset.single_le_sum (f := C) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (by omega))
    have hwidth : η * total g ≤ w := by
      dsimp only [η]
      rw [one_div, inv_mul_eq_div]
      apply (div_le_iff₀ (by positivity)).2
      have h : (total g : ℝ) ≤ 4 * (K : ℝ) * w := by exact_mod_cast hg
      linarith
    have bound := hL.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (add_le_add hwidth (by exact_mod_cast hC' : (C n : ℝ) ≤ c)))
    rw [← Nat.cast_add, Real.rpow_natCast] at bound
    exact_mod_cast bound
  · rw [hz, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    exact (hM j x).trans (Finset.sum_congr (by ext; simp) (fun _ _ => rfl))

end ChordGraph

namespace PlanarPatch

open MvPolynomial

theorem HasFormula.fintypeSum {F I A : Type*} [Field F] [Fintype A] {C : ℕ}
    {p : A → MvPolynomial I F} (hC : 1 ≤ C) (hp : ∀ a, HasFormula C (p a)) :
    HasFormula ((Fintype.card A + 1) * C) (∑ a, p a) := by
  let e := (Fintype.equivFin A).symm
  rw [← e.sum_comp p]
  exact HasFormula.finSum hC (fun i => hp (e i))

namespace CornerTable

theorem transpose_formulaBound {F I A B V : Type*} [Field F] [Fintype A] {d : V → ℕ}
    (U : CornerTable (MvPolynomial I F) d A) (M : A → B → F) {W : ℕ} (hU : U.FormulaBound W) :
    (U.transpose (fun a b => C (M a b))).FormulaBound ((Fintype.card A + 1) * (1 + W)) := by
  cases U with
  | scalar u => exact fun _ => HasFormula.fintypeSum (by omega) (fun a => (HasFormula.const _).mul (hU a))
  | stub v u => exact fun _ c => HasFormula.fintypeSum (by omega) (fun a => (HasFormula.const _).mul (hU a c))

end CornerTable
end PlanarPatch
end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_ChordGraph_BoundedPatchReplacementWiring
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.slotFace_none _root_.OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.slotFace_port _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.canonicalParent_root _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.otherEnd_reversePort _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.read_internal_owner _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.slotEquiv_internal_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.slotEquiv_stub_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.singleNumbering_stub _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.Rotation.vertexCycle_port _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.assembleNumbering_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.occurrenceGraph_vertex _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.vertex_exterior _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.vertex_internal _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closeStubs_vertex_inl _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closedCorners_inl _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closedCorners_inr _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.component_vertex_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.portStep_missing _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.portStep_port
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The coordinate wiring of an integer-width polygon graph -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped Classical BigOperators
noncomputable section

namespace ChordGraph

open SiteTensor

variable {k : ℕ}

theorem sum_port_width (g : Widths k) (i : Fin k) :
    ∑ p : (portGraph k).Port i, g p.1.1 = load i g := by
  induction g using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, Finset.sum_add_distrib, hx,hy]
  | single e m =>
    rw [load_single]
    rw [← Finset.sum_subtype (Finset.univ.filter (fun p : Chord k × Bool => (portGraph k).vertex p.1 p.2 = i)) (by simp) (fun p => Finsupp.single e m p.1)]
    rw [Finset.sum_filter]
    rw [Fintype.sum_prod_type]
    classical
    simp only [Fintype.sum_bool]
    rw [Finset.sum_eq_single e]
    · simp only [Finsupp.single_eq_same, PortGraph.vertex, portGraph, add_mul, ite_mul, one_mul,
        zero_mul]
      simp only [@eq_comm _ i, add_comm]
    · intro f _ h
      simp [Finsupp.single_eq_of_ne h]
    · simp

theorem card_state (g : Widths k) (i : Fin k) : Fintype.card (State g i) = 2^(load i g) := by
  rw [← sum_port_width]
  simp [State, PortGraph.State, Index, Fintype.card_pi, Finset.prod_pow_eq_pow_sum]

end ChordGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_PlanarPatchWiring
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.RootedMap.instFinite
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Placing port equality checks on triangulation edges

One separator table checks every original wire with those endpoints. This
includes parallel wires in either direction. A wire having a singleton state
space is automatically consistent.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical BigOperators

namespace PortGraph

variable {n : ℕ} {E K : Type*} [CommSemiring K]
variable (G : PortGraph (Fin n) E) (A : E → Type*) (S : ℕ → Type*)
variable (read : (i : Fin n) → S i.val → G.State A i)

/-- At fixed vertex states, the product of the edge tables is the indicator
of compatibility of every original wire assignment. -/
theorem wiring_eq_prod_edgeFactor {lo hi : ℕ} (T : PlanarPatch.Triangulation lo hi)
    (hT : ∀ e, ¬ Subsingleton (A e) → G.sortedEnds e ∈ T.edges) (s : ∀ i, S i) :
    G.wiring (K := K) A (fun i ↦ read i (s i.val)) =
      ∏ uv ∈ T.edges, G.edgeFactor A S read uv.1 uv.2 (s uv.1) (s uv.2) := by
  unfold wiring edgeFactor
  rw [Finset.prod_boole]
  congr 1
  apply propext
  constructor
  · rintro h ⟨u,v⟩ _
    constructor <;> rintro e ht hh <;> dsimp only at ht hh <;> subst u <;> subst v <;> exact h e
  · intro h e
    by_cases hs : Subsingleton (A e)
    · exact hs.elim _ _
    · have he := h (G.sortedEnds e) (hT e hs)
      by_cases ht : (G.tail e).val ≤ (G.head e).val
      · rw [show G.sortedEnds e = ((G.tail e).val,(G.head e).val) from
          Prod.ext (min_eq_left ht) (max_eq_right ht)] at he
        exact he.1 e rfl rfl
      · have hn := le_of_not_ge ht
        rw [show G.sortedEnds e = ((G.head e).val,(G.tail e).val) from
          Prod.ext (min_eq_right hn) (max_eq_left hn)] at he
        exact he.2 e rfl rfl

end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_BoundedPatchReplacementTerm
attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.RootedMap.instFinite _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.slotFace_none _root_.OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.slotFace_port _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.CornerTable.label_transpose _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.CornerTable.value_transpose _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.canonicalParent_root _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.otherEnd_reversePort _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.read_internal_owner _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.slotEquiv_internal_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.slotEquiv_stub_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.singleNumbering_stub _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.Rotation.picture_vertex _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.Rotation.vertexCycle_port _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.assembleNumbering_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.occurrenceGraph_vertex _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.vertex_exterior _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.vertex_internal _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closeStubs_vertex_inl _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closedCorners_inl _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closedCorners_inr _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.component_vertex_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.portStep_missing _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.portStep_port _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_restricts_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofPower_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofRaw_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.contractNew_coeff_sum _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # An ordered tensor tree for a noncrossing wiring

The triangulation sums the states at the ends of its separators. Only the
positive-width wires need an edge in the triangulation. The last corner supplies
the distinguished root stub and the other stubs appear in polygon order.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open scoped Classical BigOperators

section

open PlanarPatch

namespace CornerReplacement

private theorem site_val {n : ℕ} (i : Fin (n+1)) : site n i.val = i := by
  apply Fin.ext
  exact Nat.min_eq_left (by omega)

private theorem site_last (n : ℕ) : site n n = Fin.last n := site_val (Fin.last n)

/-- Read the distinguished boundary table as the single output of the root. -/
private theorem exists_rootTable {A V F I : Type*} [Field F] {d : V → ℕ} {v : V} {C : ℕ}
    (U : CornerTable (MvPolynomial I F) d A) (h : U.label = some v) (hc : U.FormulaBound C) :
    ∃ f : Fin (d v) → A → MvPolynomial I F, (∀ c a, HasFormula C (f c a)) ∧
      ∀ x, f (x v) = U.value x := by
  cases U with
  | scalar _ => cases h
  | stub v' u =>
    cases h
    exact ⟨fun c a => u a c, fun c a => hc a c, fun _ => rfl⟩

private theorem corner_cast {V B R : Type*} {d : V → ℕ} [CommSemiring R] {A : B → Type*}
    (U : ∀ i, CornerTable R d (A i)) (x : ∀ v, Fin (d v)) {i j : B} (h : i = j) (a : A i) :
    (U i).value x a = (U j).value x ((Equiv.cast (congrArg A h)) a) := by cases h; rfl

private theorem finRange_vals (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem <;> simp

/-- A port graph whose nontrivial wires lie on a polygon triangulation is computed
by a single ordered tree, uniformly in the boundary indices. -/
theorem exists_tree {F I E V : Type*} [Field F] [Fintype E] {n D C M : ℕ}
    (G : PortGraph (Fin (n+1)) E) (A : E → Type*) [∀ e, Fintype (A e)] [∀ e, Nonempty (A e)]
    [stateFinite : ∀ i, Fintype (G.State A i)]
    {d : V → ℕ} (U : ∀ i, CornerTable (MvPolynomial I F) d (G.State A i))
    (v : V) (hroot : (U (Fin.last n)).label = some v) (hn : 0 < n)
    (T : PlanarPatch.Triangulation 0 n)
    (hT : ∀ e, ¬ Subsingleton (A e) → G.sortedEnds e ∈ T.edges)
    (hstate : ∀ i, Fintype.card (G.State A i) ≤ M) (hpair : M * M ≤ D)
    (hlabel : ∀ i u, (U i).label = some u → d u ≤ D) (hformula : ∀ i, (U i).FormulaBound C) :
    ∃ t : OrderedTensorTree (MvPolynomial I F) d (d v),
      t.labels = (List.finRange n).filterMap (fun i => (U i.castSucc).label) ∧
      t.Bounded D ∧ t.height ≤ n ∧ t.FormulaBound (C+1) ∧
      ∀ x, t.eval x (x v) = tablePairing MvPolynomial.C (G.wiring (K := F) A)
        (fun i => (U i).value x) := by
  let S := fun i : ℕ => G.State A (site n i)
  let U' := fun i : ℕ => U (site n i)
  let read (i : Fin (n+1)) : S i.val ≃ G.State A i :=
    Equiv.cast (congrArg (G.State A) (site_val i))
  let edge := G.edgeFactor (K := MvPolynomial I F) A S (fun i => read i)
  have hroot' : (U' n).label = some v := by
    change (U (site n n)).label = some v
    rw [site_last]
    exact hroot
  obtain ⟨out, hcost, hout⟩ := exists_rootTable (U' n) hroot' (hformula _)
  let t := T.rootedTree S U' edge out
  refine ⟨t, ?_, ?_, ?_, ?_, ?_⟩
  · change (T.orderedTree S U' edge).labels = _
    rw [T.orderedTree_labels, Nat.sub_zero, ← List.range_eq_range', ← finRange_vals,
      List.filterMap_map]
    congr 1
    funext i
    change (U (site n i.castSucc.val)).label = _
    rw [site_val]
  · refine ⟨hlabel _ _ hroot, T.orderedTree_bounded S U' edge ?_ ?_⟩
    · intro i j _
      rw [Fintype.card_prod]
      exact (Nat.mul_le_mul (hstate _) (hstate _)).trans hpair
    · exact fun _ u _ _ h => hlabel _ u h
  · simpa using T.rootedTree_height_le S U' edge out
  · apply T.rootedTree_formulaBound S U' edge out (fun _ _ _ => hformula _) _ hcost
    intro i j _ a b
    unfold edge PortGraph.edgeFactor
    split
    · simpa using HasFormula.const (I := I) (1 : F)
    · simpa using HasFormula.const (I := I) (0 : F)
  · intro x
    rw [show t.eval x (x v) = _ from T.rootedTree_eval_partition hn S U' edge out x (x v)
      (fun j => (U' j).value x) (fun _ _ => rfl) (hout x)]
    unfold tablePairing
    let e := Equiv.piCongrRight read
    refine Finset.sum_nbij' e e.symm (fun _ _ => by simp)
      (fun _ _ => by simp) (fun a _ => e.symm_apply_apply a)
      (fun b _ => e.apply_symm_apply b) ?_
    intro a _
    have hw := G.wiring_eq_prod_edgeFactor (K := MvPolynomial I F) A S (fun i => read i) T hT
      (Triangulation.polygonState a)
    simp only [Triangulation.polygonState_fin] at hw
    change _ * _ = MvPolynomial.C (G.wiring A (e a)) * _
    rw [mul_comm, ← hw]
    apply congrArg₂ (· * ·)
    · change G.wiring A (e a) = MvPolynomial.C (G.wiring A (e a))
      unfold PortGraph.wiring
      split <;> simp_all
    · apply Finset.prod_congr (by ext; simp)
      intro i _
      exact corner_cast U x (site_val i) (a i)

end CornerReplacement

namespace ChordGraph

/-- A rooted polygon triangulation containing all positive-width chords. -/
theorem exists_support_triangulation {n : ℕ} (hn : 0 < n) (g : Widths (n+1))
    (hg : Noncrossing g) : ∃ T : PlanarPatch.Triangulation 0 n, ∀ e : Chord (n+1),
      g e ≠ 0 → (e.1.1.val, e.1.2.val) ∈ T.edges := by
  let W (a b : ℕ) := ∃ e : Chord (n+1), e.1.1.val = a ∧ e.1.2.val = b ∧ g e ≠ 0
  have hW : ∀ a b c d, W a c → W b d → a < b → b < c → c < d → False := by
    rintro _ _ _ _ ⟨⟨⟨a,c⟩,hac⟩, rfl, rfl, hp⟩ ⟨⟨⟨b,d⟩,hbd⟩,rfl,rfl,hq⟩ hab hbc hcd
    exact (hg (a := a) (b := b) (c := c) (d := d) hab hbc hcd).elim hp hq
  obtain ⟨T,hT⟩ := PlanarPatch.exists_triangulation W hW 0 n hn
  exact ⟨T, fun e he => hT _ _ (Nat.zero_le _) e.2 (by have := e.1.2.isLt; omega)
    ⟨e,rfl,rfl,he⟩⟩

set_option maxHeartbeats 600000 in
/-- The transformed tables of a straightening term admit a single ordered tree.
The load bound controls both endpoints of every separator, giving width `8*w`. -/
theorem noncrossing_term_tree {n w C : ℕ} {F I V : Type*} [Field F] {d : V → ℕ}
    (hn : 0 < n) (g : Widths (n+1)) (hg : Noncrossing g)
    (hload : ∀ i, load i g ≤ 4*w)
    (U : ∀ i, CornerTable (MvPolynomial I F) d ((raw F g).Leg i))
    (v : V) (hroot : (U (Fin.last n)).label = some v)
    (hlabel : ∀ i u, (U i).label = some u → d u ≤ 2^(8*w))
    (hformula : ∀ i, (U i).FormulaBound C) :
    ∃ t : OrderedTensorTree (MvPolynomial I F) d (d v),
      t.labels = (List.finRange n).filterMap (fun i => (U i.castSucc).label) ∧
      t.Bounded (2^(8*w)) ∧ t.height ≤ n ∧ t.FormulaBound (C+1) ∧
      ∀ x, t.eval x (x v) = tablePairing MvPolynomial.C (raw F g).coeff
        (fun i => (U i).value x) := by
  obtain ⟨T, hT⟩ := exists_support_triangulation hn g hg
  have hc := CornerReplacement.exists_tree (D := 2^(8*w)) (C := C) (M := 2^(4*w))
    (F := F) (I := I) (d := d) (stateFinite := (raw F g).finiteLeg) (portGraph (n+1)) (Index g) U v hroot hn T
  refine hc ?_ ?_ ?_ hlabel hformula
  · intro e he
    have hp : g e ≠ 0 := by
      intro hz
      apply he
      simp only [Index, hz, pow_zero]
      infer_instance
    simpa [PortGraph.sortedEnds,portGraph, Nat.min_eq_left e.2.le, Nat.max_eq_right e.2.le]
      using hT e hp
  · intro i
    exact (card_state g i).le.trans (Nat.pow_le_pow_right (by decide) (hload i))
  · rw [← pow_add, show 4*w+4*w=8*w by omega]

end ChordGraph
end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_CrossingWireClass
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_add _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_nsmul _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_single _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_unitChord _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_restricts_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofPower_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofRaw_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.coeffValue_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.contractNew_coeff_sum _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_le_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofCoeffs_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.rawWireDistance_self _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.withTrivialHom_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The crossing as a product of ordinary wires

The coefficient tensor with equality constraints on the diameters is the
tensor product, in the semiring of marked-site tensors, of those diameter
wires. Thus every normalized spectral point evaluates it as their product.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

namespace SiteTensor

universe v

variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]

/-- Grouping the factors represents their product in the restriction semiring. -/
theorem ofRaw_finProduct {n : ℕ} (T : Fin n → Raw.{v} I K) :
    ofRaw (Raw.finProduct T) = ∏ j, ofRaw (T j) := by
  classical
  induction n with
  | zero =>
    rw [Fin.prod_univ_zero]
    apply Quotient.sound
    apply Raw.reindex_equivalent (fun i => Equiv.equivPUnit ((j : Fin 0) → (T j).Leg i))
    intro x
    change ∏ j : Fin 0, (T j).coeff (fun i => x i j) = 1
    simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, ← ih, ← ofRaw_mul]
    apply Quotient.sound
    apply Raw.reindex_equivalent (fun i => (Fin.consEquiv (fun j => (T j).Leg i)).symm)
    intro x
    exact Fin.prod_univ_succ _

end SiteTensor

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_PortWiringClass
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.RootedMap.instFinite
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.slotFace_none _root_.OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.slotFace_port _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.canonicalParent_root _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.otherEnd_reversePort _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.read_internal_owner _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.slotEquiv_internal_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.Rotation.picture_vertex _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.Rotation.vertexCycle_port _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.assembleNumbering_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.occurrenceGraph_vertex _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.vertex_exterior _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.vertex_internal _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closeStubs_vertex_inl _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closedCorners_inl _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closedCorners_inr _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.component_vertex_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.portStep_missing _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.portStep_port _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_restricts_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofPower_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofRaw_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.contractNew_coeff_sum _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The tensor class of an arbitrary finite port wiring -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph

open SiteTensor
open scoped Classical BigOperators

variable {V E : Type} (G : PortGraph V E) (K : Type*) [Field K] [Fintype V] [Nonempty V]
    [Fintype E] (A : E → Type) [∀ e, Fintype (A e)]

omit [Fintype V] [Nonempty V] [Fintype E] in
private theorem edgeRaw_split_coeff (x : (i : V) → G.State A i) (e : E) :
    (G.edgeRaw K A e).coeff (fun i => G.splitPorts K A i (x i) e) =
      if x (G.tail e) ⟨(e,false),rfl⟩ = x (G.head e) ⟨(e,true),rfl⟩ then 1 else 0 := by
  let s : Fin 2 → A e := ![x (G.tail e) ⟨(e,false),rfl⟩, x (G.head e) ⟨(e,true),rfl⟩]
  have he : (G.edgeRaw K A e).coeff (fun i => G.splitPorts K A i (x i) e) =
      (Raw.diagonal (Fin 2) K (A e)).coeff s := by
    apply congrArg (Raw.diagonal (Fin 2) K (A e)).coeff
    funext i
    fin_cases i <;> rfl
  rw [he, Raw.diagonal_coeff_at (0 : Fin 2)]
  simp [s, Fin.forall_fin_two, eq_comm]

/-- The local port test tensor is exactly the tensor product of the independent
wires, including loops and parallel edges. -/
theorem ofRaw_rawWiring :
    ofRaw (G.rawWiring K A) = ∏ e, ofRaw (G.edgeRaw K A e) := by
  let j := (Fintype.equivFin E).symm
  rw [← Equiv.prod_comp j (fun e => ofRaw (G.edgeRaw K A e)), ← ofRaw_finProduct]
  apply ofRaw_eq_iff.mpr
  let eqv (v : V) := (G.splitPorts K A v).trans (Equiv.piCongrLeft' _ j.symm)
  apply Raw.reindex_equivalent (X := G.rawWiring K A)
    (Y := Raw.finProduct (fun i => G.edgeRaw K A (j i))) eqv
  intro (x : (i : V) → G.State A i)
  change G.wiring A x = ∏ i, (G.edgeRaw K A (j i)).coeff (fun v => G.splitPorts K A v (x v) (j i))
  simp_rw [edgeRaw_split_coeff]
  rw [Equiv.prod_comp j (fun e => if x (G.tail e) ⟨(e,false),rfl⟩ = x (G.head e) ⟨(e,true),rfl⟩ then (1:K) else 0)]
  simp only [wiring, Fintype.prod_boole]
  split_ifs <;> trivial

end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_ChordGraph_BoundedPatchReplacementClass
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The coordinate representative of a width-weighted chord graph -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace ChordGraph

open SiteTensor
open scoped BigOperators Classical

/-- The coordinate test on the individual ports represents the chord graph
class used by spectral straightening. Width-zero chords have a unique label. -/
theorem ofRaw_raw {k : ℕ} [Nonempty (Fin k)] (F : Type*) [Field F] (g : Widths k) :
    ofRaw (raw F g) = graphClass F g := by
  have he : ofRaw (raw F g) = ofRaw ((portGraph k).rawWiring F (Index g)) :=
    ofRaw_eq_iff.mpr (Raw.reindex_equivalent (X := raw F g) (Y := (portGraph k).rawWiring F (Index g))
      (fun _ => Equiv.refl _) fun _ => rfl)
  rw [he]
  rw [PortGraph.ofRaw_rawWiring]
  change (∏ e : Chord k, ofRaw ((Raw.diagonal (Fin 2) F (Fin (2 ^ g e))).group
    ![e.val.1, e.val.2])) = _
  simp_rw [ofRaw_group_diagonal_fin_pow]
  symm
  exact Finsupp.prod_fintype _ _ (fun _ => pow_zero _)

end ChordGraph

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PlanarPatch_PlanarPatchBatchCost
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.bounded_map _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchAt_leftRole _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchAt_rightRole _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchAt_rootRole _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchRoleEquiv_leftRole _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchRoleEquiv_rightRole _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchRoleEquiv_rootRole _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchRoleEquiv_symm_left _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchRoleEquiv_symm_right _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchRoleEquiv_symm_root _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.labels_map _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.leafPaths_length _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.leftRole_val _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.left_mem_branchAddresses _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.nil_mem_branchAddresses _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.owner_openChildEnd _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.owner_openOutputEnd _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.position_openChildEnd _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.position_openOutputEnd _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.rightRole_val _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.right_mem_branchAddresses _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.rootRole_val _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.stubNames_input _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.stubNames_output _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.vertices_map _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.stubEquiv_symm_input _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.stubEquiv_symm_output _root_.OAI.LinearAlgebra.SpectralBooks.RationalProgram.cost_ofDivisionFree _root_.OAI.LinearAlgebra.SpectralBooks.RationalProgram.valid_ofDivisionFree _root_.OAI.LinearAlgebra.SpectralBooks.RationalProgram.value_ofDivisionFree _root_.OAI.MatrixMultiplication.Arithmetic.Program.cost_mapInput _root_.OAI.MatrixMultiplication.Arithmetic.Program.cost_mapSource _root_.OAI.MatrixMultiplication.Arithmetic.Program.eval_mapInput _root_.OAI.MatrixMultiplication.Arithmetic.Program.eval_mapSource
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computing all pruned tables of a patch

A single program computes the table entries for all terms in the straightening
identity. The exponent is linear in the wire width when the patch size, hence
the maximum number of vertices and the triangulation depth, is fixed.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
namespace PlanarPatch

open Arithmetic

variable {F I V T : Type*} [Field F] [Fintype T] {d : V → ℕ} {q : ℕ}

/-- Compile every entry at every vertex in every summand into one program. -/
theorem compile_tree_tables {D W n : ℕ} (u : T → TrivalentTree (MvPolynomial I F) d q)
    (hb : ∀ k, (u k).Bounded D) (hn : ∀ k, (u k).vertices ≤ n)
    (hw : ∀ k, (u k).FormulaBound W) :
    ∃ (r : ℕ) (p : Program F I r) (out : (k : T) → (u k).Entry → Fin r),
      (∀ k e, registerPolynomial p (out k e) = (u k).entry e) ∧
        p.cost ≤ Fintype.card T * n * D^3 * W := by
  classical
  choose E hE hC using fun ke : (k : T) × (u k).Entry ↦ hw ke.1 ke.2
  let p := Expression.compileFamily E
  refine ⟨p.registers, p.program, fun k e ↦ p.output ⟨k,e⟩,
    fun k e ↦ (registerPolynomial_compileFamily E ⟨k,e⟩).trans (hE ⟨k,e⟩), ?_⟩
  have hc : Fintype.card ((k : T) × (u k).Entry) ≤ Fintype.card T * (n * D^3) := by
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _ : T, n * D^3 := Finset.sum_le_sum fun k _ ↦
        ((u k).card_entry_le (hb k)).trans (Nat.mul_le_mul_right _ (hn k))
      _ = _ := by simp
  rw [p.cost_eq]
  calc
    _ ≤ ∑ _ : (k : T) × (u k).Entry, W :=
      Finset.sum_le_sum fun ke _ ↦ (Nat.le_succ _).trans (hC ke)
    _ = Fintype.card ((k : T) × (u k).Entry) * W := by simp
    _ ≤ _ := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right W hc

/-- With width at most `8*w`, each pruning operation has formula growth
at most `2^(20*(w+1))`. -/
theorem contractionFactor_le_pow {D w : ℕ} (hD : D ≤ 2^(8*w)) :
    contractionFactor D ≤ 2^(20*(w+1)) := by
  have hd : D+1 ≤ 2^(8*w+1) := by
    rw [pow_succ]
    have hp : 0 < 2^(8*w) := by positivity
    omega
  calc
    _ ≤ 4 * (2^(8*w+1))^2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hd 2)
    _ = 2^(2 + (8*w+1)*2) := by rw [pow_add 2 2, pow_mul 2 (8*w+1) 2]; rfl
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

/-- The gate budget for the whole patch, with the dependence on the width
and the fixed patch parameters separated explicitly. -/
theorem patch_table_gate_budget {m n D C H w a c : ℕ}
    (hm : m ≤ 2^(w+c)) (hD : D ≤ 2^(8*w)) (hC : C ≤ 2^(a*(w+1))) :
    m*n*D^3*(contractionFactor D^(2*H+1)*C) ≤
      2^((c+1+n+24+20*(2*H+1)+a)*(w+1)) := by
  have hn : n ≤ (2 : ℕ)^n := Nat.lt_two_pow_self.le
  have bound := Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul hm hn) (Nat.pow_le_pow_left hD 3))
    (Nat.mul_le_mul (Nat.pow_le_pow_left (contractionFactor_le_pow hD) (2*H+1)) hC)
  refine bound.trans ?_
  simp only [← pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  nlinarith only [Nat.zero_le (c*w), Nat.zero_le (n*w)]

/-- For given polynomial tables, prune an entire straightening decomposition
and compute the resulting coefficients together. There are at most `2^(w+c)`
terms, bonds have dimension at most `2^(8*w)`, and the starting coefficient
weight is at most `2^(a*(w+1))`. The final program has `2^O(w+1)` gates for
fixed `c, n, H, a`. -/
theorem compile_pruned_patch_with_formulas {w c a H n D C : ℕ}
    (t : T → OrderedTensorTree (MvPolynomial I F) d q)
    (hm : Fintype.card T ≤ 2^(w+c)) (hD : D ≤ 2^(8*w))
    (hC : 1 ≤ C) (hsize : C ≤ 2^(a*(w+1)))
    (hb : ∀ k, (t k).Bounded D) (hc : ∀ k, (t k).FormulaBound C)
    (hh : ∀ k, (t k).height ≤ H)
    (hp : ∀ k, 2 ≤ (t k).labels.length) (hn : ∀ k, (t k).labels.length ≤ n+1) :
    ∃ (u : T → TrivalentTree (MvPolynomial I F) d q),
      (∀ k, (u k).labels = (t k).labels ∧ (u k).Bounded D ∧
        (u k).vertices + 2 = (t k).labels.length + 1 ∧ ∀ x, (u k).eval x = (t k).eval x) ∧
      (∀ k, (u k).FormulaBound (2^((20*(2*H+1)+a)*(w+1)))) ∧
      ∃ (r : ℕ) (p : Program F I r) (out : (k : T) → (u k).Entry → Fin r),
        (∀ k e, registerPolynomial p (out k e) = (u k).entry e) ∧
          p.cost ≤ 2^((c+1+n+24+20*(2*H+1)+a)*(w+1)) := by
  classical
  choose u hul hub huv hue huf using fun k ↦
    (t k).trivalent_pruning_formulaBound hC (hb k) (hc k) (hp k)
  refine ⟨u, fun k ↦ ⟨hul k, hub k, huv k, hue k⟩, ?_⟩
  have hweight (k : T) : (u k).FormulaBound (contractionFactor D^(2*H+1)*C) := by
    intro e
    apply (huf k e).mono
    apply Nat.mul_le_mul_right
    exact Nat.pow_le_pow_right (by unfold contractionFactor; positivity) (by have := hh k; omega)
  have hvertex (k : T) : (u k).vertices ≤ n := by have := huv k; have := hn k; omega
  obtain ⟨r,p,out,he,hs⟩ := compile_tree_tables u hub hvertex hweight
  refine ⟨fun k e => (hweight k e).mono ?_, r,p,out,he,hs.trans (patch_table_gate_budget hm hD hsize)⟩
  calc
    _ ≤ (2^(20*(w+1)))^(2*H+1) * 2^(a*(w+1)) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (contractionFactor_le_pow hD) _) hsize
    _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; ring

end PlanarPatch

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_ChordGraph_BoundedPatchReplacement
attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.bounded_map _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchAt_leftRole _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchAt_rightRole _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchAt_rootRole _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchRoleEquiv_leftRole _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchRoleEquiv_rightRole _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchRoleEquiv_rootRole _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchRoleEquiv_symm_left _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchRoleEquiv_symm_right _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchRoleEquiv_symm_root _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.labels_map _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.leafPaths_length _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.leftRole_val _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.left_mem_branchAddresses _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.nil_mem_branchAddresses _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.owner_openChildEnd _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.owner_openOutputEnd _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.position_openChildEnd _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.position_openOutputEnd _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.rightRole_val _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.right_mem_branchAddresses _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.rootRole_val _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.stubNames_input _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.stubNames_output _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.vertices_map _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.stubEquiv_symm_input _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.stubEquiv_symm_output _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closedCorners_inl _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closedCorners_inr _root_.OAI.LinearAlgebra.SpectralBooks.RationalProgram.cost_ofDivisionFree _root_.OAI.LinearAlgebra.SpectralBooks.RationalProgram.valid_ofDivisionFree _root_.OAI.LinearAlgebra.SpectralBooks.RationalProgram.value_ofDivisionFree _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply _root_.OAI.MatrixMultiplication.Arithmetic.Program.cost_mapInput _root_.OAI.MatrixMultiplication.Arithmetic.Program.cost_mapSource _root_.OAI.MatrixMultiplication.Arithmetic.Program.eval_mapInput _root_.OAI.MatrixMultiplication.Arithmetic.Program.eval_mapSource
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Replacing a bounded polygon patch by an ordinary sum of ordered trees

The straightening matrices depend only on the coordinate wiring. The entries of
the corner tables can in particular be independent polynomial indeterminates.
One division-free arithmetic program computes every entry of every pruned tree.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators

namespace ChordGraph

open SiteTensor PlanarPatch Arithmetic

private theorem transformed_cost (w : ℕ) : (2^(4*w)+1)*2+1 ≤ 2^(7*(w+1)) := by
  have h : 1 ≤ 2^(4*w) := Nat.one_le_pow _ _ (by decide)
  calc
    _ ≤ 2^(4*w)*2^3 := by omega
    _ = 2^(4*w+3) := (pow_add 2 _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

/-- The uniform bound holds for all polynomial inputs in a finite local format
representing the wiring. The final polygon site carries the distinguished output
stub, and each of the other stubs appears in the polygon order. -/
theorem bounded_replacement_in_format {F : Type*} [Field F]
    (noPlane : ¬ Nonempty (SpectralPlacementPrices F (EuclideanSpace ℝ (Fin 2))))
    (K : ℕ) (hK : 0 < K) :
    ∃ c : ℕ, ∀ {n w : ℕ}, 0 < n → n+1 ≤ 5*K → ∀ (g : Widths (n+1)),
      total g ≤ 4*K*w → (∀ i, load i g ≤ 4*w) →
      ∀ R : Raw.{0} (Fin (n+1)) F, ofRaw R = graphClass F g →
      (∀ i, Fintype.card (R.Leg i) ≤ 2^(4*w)) →
      ∀ {V I : Type} {d : V → ℕ} (U : ∀ i, CornerTable (MvPolynomial I F) d (R.Leg i))
        (v : V), (U (Fin.last n)).label = some v →
      (∀ i b, (U i).label = some b → d b ≤ 2^(8*w)) → (∀ i, (U i).FormulaBound 1) →
      let labels := (List.finRange n).filterMap (fun i => (U i.castSucc).label)
      2 ≤ labels.length →
      ∃ (L : ℕ) (u : Fin L → TrivalentTree (MvPolynomial I F) d (d v)),
        L ≤ 2^(w+c) ∧
        (∀ j, (u j).labels = labels ∧ (u j).Bounded (2^(8*w)) ∧
          (u j).vertices + 2 = labels.length + 1) ∧
        (∀ j, (u j).FormulaBound (2^((20*(2*(5*K)+1)+7)*(w+1)))) ∧
        (∀ x, tablePairing MvPolynomial.C R.coeff (fun i => (U i).value x) =
          ∑ j, (u j).eval x (x v)) ∧
        ∃ (r : ℕ) (p : Program F I r) (out : (j : Fin L) → (u j).Entry → Fin r),
          (∀ j e, registerPolynomial p (out j e) = (u j).entry e) ∧
          p.cost ≤ 2^((c+1+5*K+24+20*(2*(5*K)+1)+7)*(w+1)) := by
  obtain ⟨c,hc⟩ := bounded_patch_maps noPlane K hK
  refine ⟨c,?_⟩
  intro n w hn hnk g hg hload R hR hcard V I d U v hv hlabel hform labels hlen
  obtain ⟨L,t,M,hL,hterms,heq⟩ := hc n hnk w g hg R hR (raw F) (ofRaw_raw F)
  let U' (j : Fin L) (i : Fin (n+1)) := (U i).transpose (fun b a => MvPolynomial.C (M j i b a))
  have hlabel' (j i) : (U' j i).label = (U i).label := CornerTable.label_transpose _ _
  have hf (j i) : (U' j i).FormulaBound ((2^(4*w)+1)*2) := by
    have h := (U i).transpose_formulaBound (M j i) (hform i)
    cases hU : U i with
    | scalar f =>
      simp only [U', hU, CornerTable.transpose, CornerTable.FormulaBound] at *
      exact fun b => (h b).mono (by gcongr; exact hcard i)
    | stub s f =>
      simp only [U', hU, CornerTable.transpose, CornerTable.FormulaBound] at *
      exact fun b o => (h b o).mono (by gcongr; exact hcard i)
  choose trees hlabels hb hh hf' heval using fun j => noncrossing_term_tree hn (t j)
    (hterms j).1 (fun i => ((hterms j).2 i).trans (hload i)) (U' j) v
    ((hlabel' j _).trans hv) (fun i b h => hlabel i b ((hlabel' j i).symm.trans h)) (hf j)
  have hl (j) : (trees j).labels = labels := by
    simpa only [hlabel', labels] using hlabels j
  have hln : labels.length ≤ n := by
    exact (List.length_filterMap_le _ _).trans_eq List.length_finRange
  obtain ⟨u,hu,hformulas,r,p,out,he,hcost⟩ := compile_pruned_patch_with_formulas (w := w) (D := 2^(8*w)) (C := (2^(4*w)+1)*2+1) (c := c) (a := 7) (H := 5*K)
    (n := 5*K) trees (by simpa only [Fintype.card_fin] using hL) le_rfl (Nat.le_add_left 1 _) (transformed_cost w) hb hf'
    (fun j => (hh j).trans (Nat.le_trans (Nat.le_succ n) hnk)) (fun j => (hl j).symm ▸ hlen)
    (fun j => by rw [hl]; exact hln.trans ((Nat.le_succ _).trans (hnk.trans (Nat.le_succ _))))
  refine ⟨L,u,hL,fun j => ⟨(hu j).1.trans (hl j),(hu j).2.1,by rw [(hu j).2.2.1, hl]⟩,
    hformulas,?_,r,p,out,he,hcost⟩
  let z (j : Fin L) (b : ∀ i, R.Leg i) :=
    ∑ a, (raw F (t j)).coeff a * ∏ i, M j i (b i) (a i)
  have hz : R.coeff = ∑ j, z j := by
    ext x
    rw [Finset.sum_apply]
    exact heq x
  intro x
  rw [hz, tablePairing_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [congrFun ((hu j).2.2.2 x) (x v), heval]
  rw [tablePairing_transpose MvPolynomial.C (z j) (raw F (t j)).coeff (M j) (fun _ => Finset.sum_congr (by ext; simp) (fun _ _ => rfl))]
  congr 1
  funext i a
  exact ((U i).value_transpose (fun b s => MvPolynomial.C (M j i b s)) x a).symm

end ChordGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PlanarPatch_PlanarPatchPruneMap
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.instFintypeEntry _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchAt_leftRole _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchAt_rightRole _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchAt_rootRole _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchRoleEquiv_leftRole _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchRoleEquiv_rightRole _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchRoleEquiv_rootRole _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchRoleEquiv_symm_left _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchRoleEquiv_symm_right _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchRoleEquiv_symm_root _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.leafPaths_length _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.leftRole_val _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.left_mem_branchAddresses _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.nil_mem_branchAddresses _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.owner_openChildEnd _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.owner_openOutputEnd _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.position_openChildEnd _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.position_openOutputEnd _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.rightRole_val _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.right_mem_branchAddresses _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.rootRole_val _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.stubNames_input _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.stubNames_output _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.stubEquiv_symm_input _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.stubEquiv_symm_output
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Specializing table entries in a single ordered pruning

The tree and all its edge dimensions are shared across evaluations of the input tables.
Specializing a table by a homomorphism commutes with contraction at every boundary assignment.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

variable {V K R : Type*} {d : V → ℕ}

namespace TrivalentTree

theorem eval_map [CommSemiring K] [CommSemiring R] (f : K →+* R) {q : ℕ}
    (t : TrivalentTree K d q) (x : ∀ j, Fin (d j)) (o : Fin q) :
    (t.map f).eval x o = f (t.eval x o) := by
  induction t with
  | port v => by_cases h : o = x v <;> simp [map, eval, boundaryValue, h]
  | branch _ _ _ ih jh => simp [map, eval, triEval, ih, jh]

end TrivalentTree

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_BoundedPatchReplacementClosure
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.RootedMap.instFinite
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.slotFace_none _root_.OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.slotFace_port _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.CornerTable.label_transpose _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.CornerTable.value_transpose _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.canonicalParent_root _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.otherEnd_reversePort _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.read_internal_owner _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.slotEquiv_internal_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.slotEquiv_stub_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.roleTable_roleCoefficient _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.singleNumbering_stub _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.Rotation.picture_vertex _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.Rotation.vertexCycle_port _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.assembleNumbering_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.occurrenceGraph_vertex _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.vertex_exterior _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.vertex_internal _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.component_vertex_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.portStep_missing _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.portStep_port
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Closing the named stubs of a patch

Each stub acquires its own polygon vertex carrying an identity matrix. The
old vertices and the stub vertices can occupy any prescribed polygon sites.
Closing the stubs this way does not change the value for any boundary indices.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped Classical BigOperators
noncomputable section

namespace PortGraph

open PlanarPatch

variable {V E B J : Type*} (G : PortGraph V E) (attach : B → V) (order : V ⊕ B ≃ J)

theorem eq_closeStubPort (b : B) (p : (G.closeStubs attach order).Port (order (.inr b))) :
    p = G.closeStubPort attach order b := by
  obtain ⟨⟨e,t⟩,h⟩ := p
  rcases e with e | s
  · simp at h
  · cases t with
    | false => cases order.injective h
    | true =>
      have := Sum.inr.inj (order.injective h)
      subst s
      rfl

/-- The identity at each new vertex pins exactly one wire. This applies to loops
and parallel edges in the original graph without changing their multiplicity. -/
theorem openValue_eq_closed {R : Type*} [CommSemiring R] [Fintype E] [Fintype V] [Fintype B]
    [Fintype J] {q : ℕ} (u : G.StubTable attach (Fin q) R) (x : B → Fin q) :
    G.openValue attach u x = (G.closeStubs attach order).contraction (A := fun _ => Fin q)
      (fun i => (G.closedCorners attach order u i).value x) := by
  unfold openValue contraction
  symm
  let T (a : E ⊕ B → Fin q) := ∏ i, (G.closedCorners attach order u i).value x
    ((G.closeStubs attach order).atVertex a i)
  trans ∑ a, T a
  · exact Finset.sum_congr (by ext; simp) (fun _ _ => rfl)
  trans ∑ yz : (E → Fin q) × (B → Fin q), T (Sum.elim yz.1 yz.2)
  · exact Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow E B (Fin q)) _ _ (fun a => by
      congr 1
      funext i
      cases i <;> rfl)
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro y _
  have split (z : B → Fin q) :
      (∏ v, (G.closedCorners attach order u v).value x
        ((G.closeStubs attach order).atVertex (Sum.elim y z) v)) =
      (∏ v, u v (G.atVertex y v) (fun b => z b.1)) *
      ∏ b, (if z b = x b then (1:R) else 0) := by
    rw [← order.prod_comp (fun v => (G.closedCorners attach order u v).value x
      ((G.closeStubs attach order).atVertex (Sum.elim y z) v)), Fintype.prod_sum_type]
    simp only [closedCorners_inl, closedCorners_inr, CornerTable.value]
    rfl
  change ∑ z : B → Fin q, (∏ v, (G.closedCorners attach order u v).value x
      ((G.closeStubs attach order).atVertex (Sum.elim y z) v)) = _
  simp_rw [split, Fintype.prod_boole, ← funext_iff]
  simp

theorem closedCorners_label {R : Type*} [CommSemiring R] {q : ℕ}
    (u : G.StubTable attach (Fin q) R) (i : J) :
    (G.closedCorners attach order u i).label = stubLabel order i := by
  obtain ⟨v,rfl⟩ := order.surjective i
  cases v <;> simp [stubLabel, CornerTable.label]

theorem closedCorners_formula {F I : Type*} [Field F] {q : ℕ}
    (u : G.StubTable attach (Fin q) (MvPolynomial I F))
    (hu : ∀ v a s, HasFormula 1 (u v a s)) (i : J) :
    (G.closedCorners attach order u i).FormulaBound 1 := by
  obtain ⟨v,rfl⟩ := order.surjective i
  cases v with
  | inl v => rw [closedCorners_inl]; exact fun a => hu _ _ _
  | inr b =>
    rw [closedCorners_inr]
    intro a c
    dsimp only
    split
    · simpa using HasFormula.const (I := I) (1 : F)
    · simpa using HasFormula.const (I := I) (0 : F)

variable [Fintype V] [Fintype B] [Fintype E]

/-- All original ports, including two per loop and one per boundary stub. -/
theorem total_ports_with_stubs :
    ∑ v, (Fintype.card (G.Port v) + Fintype.card {b // attach b = v}) =
      Fintype.card E * 2 + Fintype.card B := by
  rw [Finset.sum_add_distrib, ← Fintype.card_sigma, ← Fintype.card_sigma,
    Fintype.card_congr (Equiv.sigmaFiberEquiv fun t : E × Bool => G.vertex t.1 t.2),
    Fintype.card_congr (Equiv.sigmaFiberEquiv attach), Fintype.card_prod, Fintype.card_bool]

theorem closed_size_bounds {K : ℕ} (hK : Fintype.card V ≤ K)
    (hdeg : ∀ v, Fintype.card (G.Port v) + Fintype.card {b // attach b = v} ≤ 4) :
    Fintype.card (V ⊕ B) ≤ 5*K ∧ Fintype.card (E ⊕ B) ≤ 4*K := by
  have hp := G.total_ports_with_stubs attach
  have h := Finset.sum_le_sum (s := Finset.univ) (fun v _ => hdeg v)
  rw [hp] at h
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  change Fintype.card E * 2 + Fintype.card B ≤ Fintype.card V * 4 at h
  simp only [Fintype.card_sum]
  omega

omit [Fintype V] in
theorem closed_degree_le (hdeg : ∀ v, Fintype.card (G.Port v) + Fintype.card {b // attach b = v} ≤ 4)
    (i : J) : Fintype.card ((G.closeStubs attach order).Port i) ≤ 4 := by
  obtain ⟨v,rfl⟩ := order.surjective i
  cases v with
  | inl v =>
    rw [← Fintype.card_congr (G.closeOriginalPorts attach order v), Fintype.card_sum]
    exact hdeg v
  | inr b =>
    let : Unique ((G.closeStubs attach order).Port (order (.inr b))) :=
      { default := G.closeStubPort attach order b, uniq := G.eq_closeStubPort attach order b }
    rw [Fintype.card_unique]
    decide

omit [Fintype V] [Fintype E] in
/-- Reading once around the polygon sees every stub exactly once. -/
theorem stubOrder_complete {n : ℕ} (order : V ⊕ B ≃ Fin n) :
    let l := (List.finRange n).filterMap (stubLabel order)
    l.Nodup ∧ (∀ b, b ∈ l) ∧ l.length = Fintype.card B := by
  intro l
  have inv {i : Fin n} {b : B} (h : b ∈ stubLabel order i) : i = order (.inr b) := by
    obtain ⟨v,rfl⟩ := order.surjective i
    cases v with
    | inl a => simp [stubLabel] at h
    | inr c =>
      have : c = b := by simpa [stubLabel, eq_comm] using h
      rw [this]
  have hn : l.Nodup := (List.nodup_finRange n).filterMap
    (fun i j b hi hj => (inv hi).trans (inv hj).symm)
  have hmem (b : B) : b ∈ l := List.mem_filterMap.mpr
    ⟨order (.inr b), List.mem_finRange _, by simp [stubLabel]⟩
  refine ⟨hn,hmem,?_⟩
  rw [← List.toFinset_card_of_nodup hn, show l.toFinset = Finset.univ by ext b; simp [hmem], Finset.card_univ]

omit [Fintype V] [Fintype E] in
theorem nonroot_stub_count {n : ℕ} (order : V ⊕ B ≃ Fin (n+1)) {b : B}
    (hb : order (.inr b) = Fin.last n) :
    ((List.finRange n).filterMap (fun i => stubLabel order i.castSucc)).length + 1 = Fintype.card B := by
  have h := (stubOrder_complete order).2.2
  rw [List.finRange_succ_last, List.filterMap_append, List.filterMap_map] at h
  have hlabel : stubLabel order (Fin.last n) = some b := by simp [← hb,stubLabel]
  simpa only [List.filterMap_cons, hlabel, Function.comp_def,
    List.filterMap_nil, List.length_append, List.length_cons, List.length_nil] using h

end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_PortChordWidths
attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.RootedMap.instFinite _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.slotFace_none _root_.OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.slotFace_port _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.canonicalParent_root _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.otherEnd_reversePort _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.read_internal_owner _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.slotEquiv_internal_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.slotEquiv_stub_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.singleNumbering_stub _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.Rotation.picture_vertex _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.Rotation.vertexCycle_port _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.assembleNumbering_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.occurrenceGraph_vertex _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.vertex_exterior _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.vertex_internal _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closeStubs_vertex_inl _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closedCorners_inl _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closedCorners_inr _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.component_vertex_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.portStep_missing _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.portStep_port _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_le_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.withTrivialHom_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Collecting parallel port-graph wires into chord widths -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace PortGraph

noncomputable section

open SiteTensor ChordGraph
open scoped BigOperators Classical

variable {k : ℕ} {E : Type} [Fintype E] (G : PortGraph (Fin k) E)

theorem total_chordWidths_le (w : E → ℕ) : total (G.chordWidths w) ≤ ∑ e, w e := by
  simp only [chordWidths, map_sum]
  apply Finset.sum_le_sum
  intro e _
  unfold chordWidth
  split_ifs <;> simp

theorem load_chordWidths_le (w : E → ℕ) (i : Fin k) :
    load i (G.chordWidths w) ≤ ∑ p : G.Port i, w p.1.1 := by
  rw [← Finset.sum_subtype (Finset.univ.filter (fun p : E × Bool => G.vertex p.1 p.2 = i))
    (by simp) (fun p => w p.1), Finset.sum_filter, Fintype.sum_prod_type]
  simp only [chordWidths, map_sum]
  apply Finset.sum_le_sum
  intro e _
  simp only [Fintype.sum_bool, vertex, chordWidth]
  split_ifs <;> simp_all [load_single, add_mul, eq_comm]
  omega

variable [Nonempty (Fin k)] (F : Type*) [Field F]

private theorem wireClass_loop (i : Fin k) :
    ofRaw ((Raw.diagonal (Fin 2) F (Fin 2)).group ![i,i]) = 1 := by
  let T := Raw.diagonal (Fin 2) F (Fin 2)
  have he : (![i,i] : Fin 2 → _) = fun _ => i := by funext j; fin_cases j <;> rfl
  rw [he]
  apply le_antisymm (ofRaw_le_iff.mpr (T.group_const_restricts_one _))
  apply one_le_of_ne_zero
  rw [ne_eq, ofRaw_eq_zero_iff]
  apply (T.group_ne_zero_iff _).mpr
  intro hz
  have h := congrFun hz (fun _ => (0 : Fin 2))
  change (Raw.diagonal (Fin 2) F (Fin 2)).coeff (fun _ => (0 : Fin 2)) = 0 at h
  simp only [Raw.diagonal_coeff_at (0 : Fin 2), forall_const, ↓reduceIte, one_ne_zero] at h

omit [Fintype E] in
private theorem edgeRaw_chordWidth (e : E) (w : E → ℕ) :
    graphClass F (G.chordWidth e (w e)) = ofRaw (G.edgeRaw F (fun j => Fin (2 ^ w j)) e) := by
  rw [edgeRaw, ofRaw_group_diagonal_fin_pow]
  unfold chordWidth
  split_ifs with h h'
  · rw [graphClass_single]; rfl
  · rw [graphClass_single]
    exact congrArg (· ^ w e) (ofRaw_eq_iff.mpr (Raw.grouped_wire_symm F (Fin 2) (G.head e) (G.tail e)))
  · have he : G.tail e = G.head e := le_antisymm (le_of_not_gt h') (le_of_not_gt h)
    rw [he, wireClass_loop, graphClass_zero, one_pow]

/-- Reorienting edges, packing parallel wire words together, and removing
self-loops gives exactly the class of the original equality tensor. -/
theorem ofRaw_rawWiring_eq_graphClass (w : E → ℕ) :
    ofRaw (G.rawWiring F (fun e => Fin (2 ^ w e))) = graphClass F (G.chordWidths w) := by
  rw [ofRaw_rawWiring, chordWidths]
  have h (s : Finset E) :
      graphClass F (∑ e ∈ s, G.chordWidth e (w e)) = ∏ e ∈ s, ofRaw (G.edgeRaw F (fun j => Fin (2 ^ w j)) e) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert e s he ih =>
      simp only [Finset.sum_insert he, graphClass_add, Finset.prod_insert he, ih, edgeRaw_chordWidth]
  exact (h Finset.univ).symm

end
end PortGraph

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_BoundedPatchReplacementOpen
attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.RootedMap.instFinite _root_.OAI.LinearAlgebra.SpectralBooks.UniformDecorations.instNonemptyTag
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.slotFace_none _root_.OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.slotFace_port _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchAt_leftRole _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchAt_rightRole _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchAt_rootRole _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchRoleEquiv_leftRole _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchRoleEquiv_rightRole _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchRoleEquiv_rootRole _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchRoleEquiv_symm_left _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchRoleEquiv_symm_right _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchRoleEquiv_symm_root _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.leafPaths_length _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.leftRole_val _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.left_mem_branchAddresses _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.nil_mem_branchAddresses _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.owner_openChildEnd _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.owner_openOutputEnd _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.position_openChildEnd _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.position_openOutputEnd _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.rightRole_val _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.right_mem_branchAddresses _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.rootRole_val _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.stubNames_input _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.stubNames_output _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.canonicalParent_root _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.otherEnd_reversePort _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.stubEquiv_symm_input _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.stubEquiv_symm_output _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.read_internal_owner _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.slotEquiv_internal_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.slotEquiv_stub_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.roleTable_roleCoefficient _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.singleNumbering_stub _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.Rotation.picture_vertex _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.Rotation.vertexCycle_port _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.assembleNumbering_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.occurrenceGraph_vertex _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.vertex_exterior _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.vertex_internal _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.component_vertex_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.portStep_missing _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.portStep_port _root_.OAI.LinearAlgebra.SpectralBooks.RationalProgram.cost_ofDivisionFree _root_.OAI.LinearAlgebra.SpectralBooks.RationalProgram.valid_ofDivisionFree _root_.OAI.LinearAlgebra.SpectralBooks.RationalProgram.value_ofDivisionFree _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply _root_.OAI.MatrixMultiplication.Arithmetic.Program.cost_mapInput _root_.OAI.MatrixMultiplication.Arithmetic.Program.cost_mapSource _root_.OAI.MatrixMultiplication.Arithmetic.Program.eval_mapInput _root_.OAI.MatrixMultiplication.Arithmetic.Program.eval_mapSource
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The patch replacement theorem on the original open incidence graph -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators

namespace PortGraph

open SiteTensor ChordGraph PlanarPatch Arithmetic

variable {V E B : Type} [Fintype E] [Fintype V] [Fintype B]

omit [Fintype B] in
/-- Specialize the independent input entries to any tables over a commutative
algebra. The enumeration of internal assignments is unchanged. -/
theorem specialize_inputTable (G : PortGraph V E) (attach : B → V) (q : ℕ)
    {F R : Type*} [Field F] [CommSemiring R] (h : F →+* R) (u : G.StubTable attach (Fin q) R)
    (x : B → Fin q) :
    MvPolynomial.eval₂Hom h (fun e : G.PatchEntry attach q => u e.1 e.2.1 e.2.2)
      (G.openValue attach (G.inputTable attach q F) x) = G.openValue attach u x := by
  simp [openValue, inputTable]

private theorem card_le_transport {α : Type*} {f g : Fintype α} {N : ℕ}
    (h : @Fintype.card α f ≤ N) : @Fintype.card α g ≤ N := by
  cases Subsingleton.elim f g
  exact h

private theorem contraction_eq_raw_pairing {J D : Type} [Fintype J] [Fintype D]
    {F R : Type*} [Field F] [CommSemiring R] (h : F →+* R)
    (H : PortGraph J D) (A : D → Type) [∀ e, Fintype (A e)]
    (U : ∀ j, (H.rawWiring F A).Leg j → R) :
    H.contraction (A := A) U = tablePairing h (H.rawWiring F A).coeff U := by
  unfold rawWiring at U ⊢
  dsimp only at U ⊢
  rw [contraction_eq_wiring]
  unfold tablePairing
  apply Finset.sum_congr (by ext; simp)
  intro a _
  congr 1
  unfold wiring
  split <;> simp

set_option maxHeartbeats 1200000 in
/-- The large-stub case of patch replacement. The closure uses an arbitrary polygon
numbering with the prescribed boundary order, ending at the designated root.
The symbolic trees and the program for their entries depend only on this numbering,
the original incidence map, and the ground field. -/
theorem large_stub_replacement {F : Type*} [Field F]
    (noPlane : ¬ Nonempty (SpectralPlacementPrices F (EuclideanSpace ℝ (Fin 2))))
    (K : ℕ) (hK : 0 < K) :
    ∃ c : ℕ, ∀ {V E B : Type} [Fintype E] [Fintype V] [Fintype B] (G : PortGraph V E) (attach : B → V) (w n : ℕ)
      (order : V ⊕ B ≃ Fin (n+1)) (b : B), order (.inr b) = Fin.last n →
      Fintype.card V ≤ K → (∀ v, Fintype.card (G.Port v) + Fintype.card {s // attach s = v} ≤ 4) →
      4 ≤ Fintype.card B →
      ∃ (L : ℕ) (u : Fin L → TrivalentTree (MvPolynomial (G.PatchEntry attach (2^w)) F)
        (fun _ : B => 2^w) (2^w)),
        L ≤ 2^(w+c) ∧
        (∀ j, (u j).labels = (List.finRange n).filterMap (fun i => stubLabel order i.castSucc) ∧
          (u j).Bounded (2^(8*w)) ∧ (u j).vertices + 2 = Fintype.card B) ∧
        (∀ j, (u j).FormulaBound (2^((20*(2*(5*K)+1)+7)*(w+1)))) ∧
        (∀ x, G.openValue attach (G.inputTable attach (2^w) F) x = ∑ j, (u j).eval x (x b)) ∧
        ∃ (r : ℕ) (p : Program F (G.PatchEntry attach (2^w)) r) (out : (j : Fin L) → (u j).Entry → Fin r),
          (∀ j e, registerPolynomial p (out j e) = (u j).entry e) ∧
          p.cost ≤ 2^((c+1+5*K+24+20*(2*(5*K)+1)+7)*(w+1)) := by
  obtain ⟨c,hc⟩ := bounded_replacement_in_format noPlane K hK
  refine ⟨c,?_⟩
  intro V E B _ _ _ G attach w n order b hroot hVK hdeg hlarge
  let H := G.closeStubs attach order
  let g := H.chordWidths (fun _ => w)
  let A := fun _ : E ⊕ B => Fin (2^w)
  let R := H.rawWiring F A
  let table := G.inputTable attach (2^w) F
  let U : ∀ i, CornerTable (MvPolynomial (G.PatchEntry attach (2^w)) F) (fun _ : B => 2^w) (R.Leg i) :=
    G.closedCorners attach order table
  obtain ⟨hv,he⟩ := G.closed_size_bounds attach hVK hdeg
  have hverts := Fintype.card_congr order
  rw [Fintype.card_fin] at hverts
  have hsum : total g ≤ 4*K*w := (H.total_chordWidths_le _).trans (by simpa using Nat.mul_le_mul_right w he)
  have hdeg' (i) : Fintype.card (H.Port i) ≤ 4 :=
    card_le_transport (G.closed_degree_le attach order hdeg i)
  have hload i : load i g ≤ 4*w := (H.load_chordWidths_le _ i).trans
    (by simpa using Nat.mul_le_mul_right w (hdeg' i))
  have hstate i : Fintype.card (R.Leg i) ≤ 2^(4*w) := by
    have h : Fintype.card (H.Port i → Fin (2^w)) ≤ 2^(4*w) := by
      rw [Fintype.card_fun, Fintype.card_fin, ← pow_mul, mul_comm]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right w (hdeg' i))
    exact card_le_transport h
  have hUF (i) : (U i).FormulaBound 1 :=
    G.closedCorners_formula attach order table (fun v a s => HasFormula.input _) i
  have hUlabel (i) : (U i).label = stubLabel order i := G.closedCorners_label attach order table i
  have hlab : (List.finRange n).filterMap (fun i => (U i.castSucc).label) =
      (List.finRange n).filterMap (fun i => stubLabel order i.castSucc) := by simp only [hUlabel]
  have hlen := nonroot_stub_count order hroot
  have hn : 0 < n := by rw [Fintype.card_sum] at hverts; omega
  obtain ⟨L,u,hL,hu,hform,hval,r,p,out,hp,hcost⟩ := hc hn (hverts ▸ hv) g hsum hload R
    (H.ofRaw_rawWiring_eq_graphClass F _) hstate U b
    (by rw [hUlabel, ← hroot]; simp [stubLabel])
    (fun _ _ _ => Nat.pow_le_pow_right (by decide) (by omega : w ≤ 8*w)) hUF
    (by rw [hlab]; omega)
  refine ⟨L,u,hL,fun j => ⟨?_,(hu j).2.1,?_⟩,hform,?_,r,p,out,hp,hcost⟩
  · simpa only [hlab] using (hu j).1
  · have hj := (hu j).2.2
    simpa only [hlab, hlen] using hj
  · intro x
    rw [G.openValue_eq_closed attach order table x]
    refine Eq.trans ?_ (hval x)
    exact contraction_eq_raw_pairing MvPolynomial.C H A (fun i => (U i).value x)

end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_BoundedPatchReplacementOrder
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Realizing a prescribed stub order by a polygon numbering -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace PortGraph

variable {V B : Type*} {m b : ℕ}

theorem polygonOrder_stubs (old : V ≃ Fin m) (stubs : B ≃ Fin (b+1)) :
    (List.finRange (m+b)).filterMap (fun i => stubLabel (polygonOrder old stubs) i.castSucc) =
      (List.finRange b).map (fun i => stubs.symm i.castSucc) := by
  have split : List.finRange (m+b) =
      (List.finRange m).map (Fin.castAdd b) ++ (List.finRange b).map (Fin.natAdd m) := by
    have he : (fun i : Fin m => Fin.castLE (Nat.le_add_right m b) i) = Fin.castAdd b :=
      funext (fun _ => Fin.ext rfl)
    simpa [List.ofFn_eq_map, he] using (List.ofFn_add (f := id (α := Fin (m+b))))
  rw [split,List.filterMap_append,List.filterMap_map,List.filterMap_map]
  have hl (i : Fin m) : stubLabel (polygonOrder old stubs) (i.castAdd b).castSucc = none := by
    have pos : (i.castAdd b).castSucc = polygonOrder old stubs (.inl (old.symm i)) := by
      simp [polygonOrder, finSumFinEquiv_apply_left]
      rfl
    simp [pos,stubLabel]
  have hr (i : Fin b) : stubLabel (polygonOrder old stubs) (Fin.natAdd m i).castSucc =
      some (stubs.symm i.castSucc) := by
    have pos : (Fin.natAdd m i).castSucc = polygonOrder old stubs (.inr (stubs.symm i.castSucc)) := by
      simp [polygonOrder, finSumFinEquiv_apply_right]
    simp [pos,stubLabel]
  have hnone : (List.finRange m).filterMap
      ((fun i : Fin (m+b) => stubLabel (polygonOrder old stubs) i.castSucc) ∘ Fin.castAdd b) = [] :=
    List.filterMap_eq_nil_iff.mpr (fun i _ => hl i)
  rw [hnone, List.nil_append]
  have hh : (fun i : Fin (m+b) => stubLabel (polygonOrder old stubs) i.castSucc) ∘ Fin.natAdd m =
      some ∘ (fun i : Fin b => stubs.symm i.castSucc) := funext hr
  rw [hh, List.filterMap_eq_map]

end PortGraph

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_BoundedPatchReplacementPrescribed
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.RootedMap.instFinite
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Patch replacement with a prescribed cyclic order on the named stubs -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators

namespace PortGraph

open PlanarPatch Arithmetic

/-- A cut of the prescribed cyclic order lists the stubs in `Fin (b+1)`, with
the last one serving as the root. The wiring alone determines the list of
trees. Their symbolic identity specializes to every assignment of patch entries
over every commutative ground-field algebra. -/
theorem ordered_patch_replacement {F : Type*} [Field F]
    (noPlane : ¬ Nonempty (SpectralPlacementPrices F (EuclideanSpace ℝ (Fin 2))))
    (K : ℕ) (hK : 0 < K) :
    ∃ c : ℕ, ∀ {V E B : Type} [Fintype E] [Fintype V] [Fintype B]
      (G : PortGraph V E) (attach : B → V) (w b : ℕ) (stubs : B ≃ Fin (b+1)),
      Fintype.card V ≤ K → (∀ v, Fintype.card (G.Port v) + Fintype.card {s // attach s = v} ≤ 4) →
      3 ≤ b →
      ∃ (L : ℕ) (u : Fin L → TrivalentTree (MvPolynomial (G.PatchEntry attach (2^w)) F)
        (fun _ : B => 2^w) (2^w)), L ≤ 2^(w+c) ∧
        (∀ j, (u j).labels = (List.finRange b).map (fun i => stubs.symm i.castSucc) ∧
          (u j).Bounded (2^(8*w)) ∧ (u j).vertices + 2 = Fintype.card B) ∧
        (∀ j, (u j).FormulaBound (2^((20*(2*(5*K)+1)+7)*(w+1)))) ∧
        (∀ {R : Type*} [CommSemiring R] (h : F →+* R) (T : G.StubTable attach (Fin (2^w)) R)
          (x : B → Fin (2^w)), G.openValue attach T x =
            ∑ j, ((u j).map (MvPolynomial.eval₂Hom h (fun e : G.PatchEntry attach (2^w) =>
              T e.1 e.2.1 e.2.2))).eval x (x (stubs.symm (Fin.last b)))) ∧
        ∃ (r : ℕ) (p : Program F (G.PatchEntry attach (2^w)) r) (out : (j : Fin L) → (u j).Entry → Fin r),
          (∀ j e, registerPolynomial p (out j e) = (u j).entry e) ∧
          p.cost ≤ 2^((c+1+5*K+24+20*(2*(5*K)+1)+7)*(w+1)) := by
  obtain ⟨c,hc⟩ := large_stub_replacement noPlane K hK
  refine ⟨c,?_⟩
  intro V E B _ _ _ G attach w b stubs hv hd hlarge
  let old := Fintype.equivFin V
  let order := polygonOrder old stubs
  have hb : Fintype.card B = b+1 := (Fintype.card_congr stubs).trans (Fintype.card_fin _)
  obtain ⟨L,u,hL,hu,hw,hval,hprog⟩ := hc G attach w (Fintype.card V + b) order
    (stubs.symm (Fin.last b)) (polygonOrder_root old stubs) hv hd (by omega)
  refine ⟨L,u,hL,fun j => ⟨(hu j).1.trans (polygonOrder_stubs old stubs),(hu j).2⟩,
    hw,?_,hprog⟩
  intro R _ h T x
  let f := MvPolynomial.eval₂Hom h (fun e : G.PatchEntry attach (2^w) => T e.1 e.2.1 e.2.2)
  calc
    _ = f (G.openValue attach (G.inputTable attach (2^w) F) x) :=
      (G.specialize_inputTable attach _ h T x).symm
    _ = ∑ j, f ((u j).eval x (x (stubs.symm (Fin.last b)))) := by rw [hval, map_sum]
    _ = _ := Finset.sum_congr rfl (fun j _ => ((u j).eval_map f _ _).symm)

end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_RecordReplacementOrder
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeRoleTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeStubTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeWireTemplate _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Numbered old patch inputs and the stub names in polygon order -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace PortGraph.PatchShape

open UniformDecorations

variable {K : ℕ} (R : PatchShape K)

theorem total_degree (v : R.Vertex) :
    Fintype.card (R.toPiece.graph.Port v) + Fintype.card {s // R.toPiece.attach s = v} =
      (R.typeAt v).degree.val := by
  simpa only [LocalPorts, Fintype.card_sum, Fintype.card_fin] using Fintype.card_congr (R.slotEquiv v)

theorem total_degree_le (v : R.Vertex) :
    Fintype.card (R.toPiece.graph.Port v) + Fintype.card {s // R.toPiece.attach s = v} ≤ 4 :=
  (R.total_degree v).le.trans (Nat.le_of_lt_succ (R.typeAt v).degree.isLt)

end PortGraph.PatchShape

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_RecordReplacementList
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeRoleTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeStubTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeWireTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.instFintypeLabelAcceptedFamilyOfRoleLabel _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.slotFace_none _root_.OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.slotFace_port _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchAt_leftRole _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchAt_rightRole _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchAt_rootRole _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchRoleEquiv_leftRole _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchRoleEquiv_rightRole _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchRoleEquiv_rootRole _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchRoleEquiv_symm_left _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchRoleEquiv_symm_right _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchRoleEquiv_symm_root _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.leftRole_val _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.rightRole_val _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.rootRole_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchRecord.mem_occurrence _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.stubEquiv_symm_input _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.stubEquiv_symm_output _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.template_direction _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.contourForest_stub _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.endEquiv_pieceContour _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.endEquiv_pieceContourTurn _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.endEquiv_pieceForest _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.singleMate_eq_one _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.acceptedEquiv_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.acceptedRep_role _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.roleTable_roleCoefficient _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.singleNumbering_stub _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.assembleNumbering_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.occurrenceGraph_vertex _root_.OAI.LinearAlgebra.SpectralBooks.RationalProgram.cost_ofDivisionFree _root_.OAI.LinearAlgebra.SpectralBooks.RationalProgram.valid_ofDivisionFree _root_.OAI.LinearAlgebra.SpectralBooks.RationalProgram.value_ofDivisionFree _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.readName_name
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The record-indexed list of planar replacements

The canonical spanning-tree contour determines all boundary indices. The
symbolic patch program uses one variable per old vertex table entry. Renaming
these variables to the addresses of the shared tables preserves formula weight.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators

namespace PortGraph.PatchShape

open PlanarPatch Arithmetic UniformDecorations MvPolynomial

private theorem hasFormula_relabel {F I J : Type*} [Field F] (f : I → J) {C : ℕ}
    {p : MvPolynomial I F} (hp : HasFormula C p) :
    HasFormula C (eval₂Hom MvPolynomial.C (fun i => X (f i)) p) := by
  obtain ⟨e,rfl,hc⟩ := hp
  have go (t : Expression F I) : ∃ t' : Expression F J, expressionPolynomial t' =
      eval₂Hom MvPolynomial.C (fun i => X (f i)) (expressionPolynomial t) ∧ t'.cost = t.cost := by
    induction t with
    | constant c => exact ⟨.constant c, by simp only [expressionPolynomial, eval₂Hom_C],rfl⟩
    | input i => exact ⟨.input (f i), by simp only [expressionPolynomial, eval₂Hom_X'],rfl⟩
    | add l r il ir =>
      obtain ⟨a,ha,ca⟩ := il
      obtain ⟨b,hb,cb⟩ := ir
      exact ⟨.add a b, by simp only [expressionPolynomial, map_add, ha, hb],
        by simp [Expression.cost, ca, cb]⟩
    | sub l r il ir =>
      obtain ⟨a,ha,ca⟩ := il
      obtain ⟨b,hb,cb⟩ := ir
      exact ⟨.sub a b, by simp only [expressionPolynomial, map_sub, ha, hb],
        by simp [Expression.cost, ca, cb]⟩
    | mul l r il ir =>
      obtain ⟨a,ha,ca⟩ := il
      obtain ⟨b,hb,cb⟩ := ir
      exact ⟨.mul a b, by simp only [expressionPolynomial, map_mul, ha, hb],
        by simp [Expression.cost, ca, cb]⟩
  obtain ⟨u,hu,hcost⟩ := go e
  exact ⟨u,hu, hcost ▸ hc⟩

private theorem tree_formula_map {F I J V : Type*} [Field F] {d : V → ℕ}
    (f : I → J) {q C : ℕ} (t : TrivalentTree (MvPolynomial I F) d q) (hf : t.FormulaBound C) :
    (t.map (eval₂Hom MvPolynomial.C (fun i => X (f i)))).FormulaBound C := by
  induction t with
  | port => exact fun e => nomatch e
  | branch B l r hl hr =>
    rintro (⟨i,a,b⟩ | (e | e))
    · exact hasFormula_relabel f (hf (.inl (i,a,b)))
    · exact hl (fun e => hf (.inr (.inl e))) e
    · exact hr (fun e => hf (.inr (.inr e))) e

/-- The same list-length constant works for every valid shape and every old
width. In the direct case the list has precisely one element, even on the
scalar patch. List indices remain distinguishable if two tree tensors agree. -/
theorem recordCatalogue {F : Type} [Field F]
    (noPlane : ¬ Nonempty (SpectralPlacementPrices F (EuclideanSpace ℝ (Fin 2))))
    (K : ℕ) (hK : 0 < K) :
    ∃ c : ℕ, ∀ (R : PatchShape K) (hc : R.InternallyConnected) (w : ℕ),
      ∃ (L : ℕ) (u : Fin L → R.RecordTerm hc w F), L ≤ 2^(w+c) ∧
        ∀ x, R.oldValue (fun θ a => X ⟨θ,a⟩) x = ∑ j, (u j).value x := by
  obtain ⟨c,hc⟩ := ordered_patch_replacement noPlane K hK
  refine ⟨c,?_⟩
  intro R hconn w
  by_cases small : Fintype.card R.Stub ≤ 3
  · refine ⟨1, fun _ => .direct small, Nat.one_le_pow _ _ (by decide), ?_⟩
    intro x
    simp [RecordTerm.value]
  let b := Fintype.card R.Stub - 1
  have card : Fintype.card R.Stub = b+1 := by dsimp [b]; omega
  let e := R.contourSlots hconn card
  let G := R.toPiece.graph
  let A := R.toPiece.attach
  obtain ⟨L,trees,hL,ht,hf,he,-⟩ := hc G A w b e (by
    change Fintype.card (Fin R.size.val) ≤ K
    simpa using Nat.le_of_lt_succ R.size.isLt) R.total_degree_le (by omega)
  let addr (i : G.PatchEntry A (2^w)) := R.oldAddress i.1 i.2.1 i.2.2
  let U (θ : MapType) (a : Fin θ.degree.val → Bits w) : MvPolynomial (Address w) F := X ⟨θ,a⟩
  let φ := eval₂Hom MvPolynomial.C (fun i => X (R := F) (addr i))
  let u (j : Fin L) : R.RecordTerm hconn w F :=
    .pruned card (by omega) ((trees j).map φ) (by simpa using (ht j).1)
      (by simpa using (ht j).2.1) (by simpa using (ht j).2.2)
      (fun e => ((tree_formula_map addr _ (hf j)) e).mono (Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_right _ (Nat.le_max_right ..))))
  exact ⟨L,u,hL,fun x => he MvPolynomial.C (R.oldTable U) x⟩

end PortGraph.PatchShape

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_RecordReplacementCatalogue
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Shared template catalogue, root flags and table entries of one round -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators
namespace PortGraph

open UniformDecorations ReplacementTemplate

namespace ShapeCatalogue

/-- The constant in the list-length bound is uniform over the old width and record. -/
theorem nonempty_of_noPlane_q683_oai {F : Type} [Field F]
    (h : ¬ Nonempty (SpectralPlacementPrices F (EuclideanSpace ℝ (Fin 2))))
    {K : ℕ} (hK : 0 < K) :
    ∃ c : ℕ, ∀ w, Nonempty (ShapeCatalogue F K w c) := by
  obtain ⟨c,run⟩ := PatchShape.recordCatalogue h K hK
  refine ⟨c,fun w => ?_⟩
  choose L u bound value using fun R hconn => run R hconn w
  exact ⟨⟨L,u,bound,value⟩⟩

open ReplacementChoices

end ShapeCatalogue
end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end

theorem solution : type_of% @OAI.LinearAlgebra.SpectralBooks.PortGraph.ShapeCatalogue.nonempty_of_noPlane_q683_oai := @OAI.LinearAlgebra.SpectralBooks.PortGraph.ShapeCatalogue.nonempty_of_noPlane_q683_oai
