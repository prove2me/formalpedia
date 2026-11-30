-- Prove2me | solution 1 for OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutInheritedSeamColumns_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-30T18:23:08.47905+00:00
-- url     : https://prove2.me/submissions/302837c6-4877-4d96-b051-654b37da3047

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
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
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.List
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Logic.Equiv.Bool
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Sum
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
import Mathlib.Order.ModularLattice
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_09.hex_a4.Def_OAICharVarSeams000
import Definitions.hex_c1.hex_28.Def_OAIQ529CVS000
import Theorems.hex_ea.hex_f1.Thm_OAI_IntegralCharacterVarieties_SurfacePresentation_Diagram_port_coordinates_blockIndex
import Theorems.hex_78.hex_30.Thm_OAI_IntegralCharacterVarieties_SurfacePresentation_Diagram_sigmaFinCongr_symm_val
import Theorems.hex_e3.hex_93.Thm_OAI_IntegralCharacterVarieties_SurfacePresentation_Diagram_sigmaFinRefl_symm_val

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Frames_InheritedFrames
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence VertexTable MatrixExpression NamedBandGrades

variable {F S V K : Type} {arity : S → ℕ} [Field K]
    (D : Diagram F S V arity) (q : S) [Finite V]
    {f h : (((i : Fin (arity q)) × Fin (D.childDim q i)) → K) ≃ₗ[K]
      (Fin (D.rank (D.ports.facet ⟨q,none⟩)) → K)}
    (w : IdentifiedBand (D.childDim q) f h)
variable (s : S) (b : Bool)
local notation "oo" => D.ports.attach.symm (s,b)
local notation "ha" => D.ports.attach.apply_symm_apply (s,b)
local notation "h0" => congrArg Prod.fst (ha)

lemma cutInheritedColumns_childEnumeration :
    D.CutInheritedChildLabels q w s b := by
  intro i
  change (((D.ports.kind (oo).1).childEnumeration (oo).2)
    ((D.ports.childEquiv (oo)).symm ((finCongr (congrArg arity (h0))).symm i.1))).val=_
  simp only [PortAssembly.childEquiv,Equiv.symm_trans_apply,Equiv.apply_symm_apply]
  rfl

lemma cutInheritedColumns_value :
    D.CutInheritedColumnValues q w s b := by
  intro i
  change (D.portNamedColumns (oo) ((D.namedColumnsMatch (h0)).symm i)).2.val=i.2.val
  exact (sigmaFinRefl_symm_val (m := D.childDim (D.ports.attach (oo)).1)
    (D.ports.childEquiv (oo)) _).trans
    (sigmaFinCongr_symm_val (m := D.childDim s)
      (finCongr (congrArg arity (h0)))
      (fun j=>congrArg (fun a=>D.rank (D.ports.facet a)) (side_child_congr (h0) j)) i)

end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Frames_InheritedSeams
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence VertexTable MatrixExpression NamedBandGrades
variable {F S V K : Type} {arity : S → ℕ} [Field K]
    (D : Diagram F S V arity) (q : S) [Finite V]
    {f h : (((i : Fin (arity q)) × Fin (D.childDim q i)) → K) ≃ₗ[K]
      (Fin (D.rank (D.ports.facet ⟨q,none⟩)) → K)}
    (w : IdentifiedBand (D.childDim q) f h) (s : S)
local notation "C" => D.refinedCutDiagram q w.shape rfl w.rowRanks w.colRanks

lemma cutInheritedSeamColumns_coordinates_oai (b : Bool) (hs : s≠q) :
    D.CutInheritedSeamColumnCoordinates q w s b hs := by
  change ((D.cutInheritedColumns q w s b).trans
    ((C).portColumnIndex ⟨.inl (D.ports.attach.symm (s,b)).1,(D.ports.attach.symm (s,b)).2⟩)).trans
    (finCongr (congrArg (C).seamDim (congrArg Prod.fst (D.cutInherited_attach q w s b hs))))=
    D.cutInheritedSeamColumns q w s
  apply (C).port_coordinates_blockIndex (D.childDim s) _ _ b
    (D.cutInherited_attach q w s b hs)
    (finCongr (D.cutOldSeam_arity q w.shape s).symm)
    (fun i => (D.cutOldSideRank q w.shape rfl w.rowRanks w.colRanks s (some i)).symm)
    (D.cutInheritedColumns q w s b)
  · intro i
    exact D.cutInheritedColumns_childEnumeration q w s b i
  · exact D.cutInheritedColumns_value q w s b

end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end

theorem solution : type_of% @OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutInheritedSeamColumns_coordinates_oai := @OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutInheritedSeamColumns_coordinates_oai
