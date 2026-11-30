-- Prove2me | solution 1 for OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.producedMarkedValues_allSeams
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-30T18:25:58.78629+00:00
-- url     : https://prove2.me/submissions/653feeb9-ede6-4e51-87f6-f6b73c942edd
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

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
import Definitions.hex_73.hex_b1.Def_OAICharVarSeams002
import Definitions.hex_13.hex_26.Def_OAICharVarSeams004
import Definitions.hex_6e.hex_05.Def_OAICharVarSeams008
import Definitions.hex_28.hex_e9.Def_OAICharVarSeams009
import Definitions.hex_fd.hex_a6.Def_OAIQ529CVS005
import Theorems.hex_79.hex_3d.Thm_OAI_IntegralCharacterVarieties_SurfacePresentation_Diagram_markedCut_allSeams
import Theorems.hex_9e.hex_a3.Thm_OAI_IntegralCharacterVarieties_SurfacePresentation_Diagram_producedCutSeed_namedSeam

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Foundation_BandCut
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Generator coordinates for a nonseparating cut

The cut sides and endpoint frames determine the new generator coordinates.
Their seam and vertex equations follow from the full-block refinement identities.
-/

noncomputable section
open scoped Classical Matrix

namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
variable {A : Type} [CommRing A]

lemma rebaseUnit_trans {l m n : ℕ} (h : l=m) (k : m=n)
    (x : (Matrix (Fin l) (Fin l) A)ˣ) :
    rebaseUnit k (rebaseUnit h x)=rebaseUnit (h.trans k) x := by subst n; subst m; rfl

end IntegralCharacterVarieties.SurfacePresentation.Diagram

end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Seams_ProducedDiagram
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# A marked diagram from a field-valued solution

A solution of positive genus determines the band, marked diagram,
punctures, frames, and generator values for a nonseparating cut.
-/

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence VertexTable MatrixExpression NamedBandGrades HomTransport
variable {F S V R K : Type} {arity : S → ℕ} [CommRing R] [Field K] [Algebra R K]
    (D : Diagram F S V arity) (q : S)

variable [Finite V]
    (hg : 0 < D.genus (D.bandCutParent q))
    (P : D.Punctures R) (x : D.Solution P K)
    (b0 : Fin (D.boundaryCount (D.bandCutParent q)))
    (i0 : Fin (D.boundaryLength (D.bandCutParent q) b0))

omit [Finite V] in
lemma bandCutMirror_rebase
    (g : (e : D.Generator) → (Matrix (Fin (D.generatorRank e)) (Fin (D.generatorRank e)) K)ˣ)
    (J T : D.BandCutUnit (A:=K) q) :
    rebaseUnit (D.seamRank q).symm (T⁻¹*J⁻¹*D.bandCutP q g*T)=
      (rebaseUnit (D.seamRank q).symm T)⁻¹ *
      (rebaseUnit (D.seamRank q).symm J)⁻¹ * (show (Matrix (Fin (D.rank (D.ports.facet ⟨q,none⟩)))
        (Fin (D.rank (D.ports.facet ⟨q,none⟩))) K)ˣ from g (.side ⟨q,none⟩)) *
      rebaseUnit (D.seamRank q).symm T := by
  simp only [bandCutP]
  erw [map_mul, map_mul, map_mul, map_inv, map_inv, rebaseUnit_trans, rebaseUnit_refl]

end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Seams_ProducedSolution
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# A solution on the produced marked diagram

Every seam of the produced marked diagram satisfies its framed flag
equation. The surface, seam, and vertex equations assemble a field-valued solution.
-/

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence VertexTable MatrixExpression NamedBandGrades HomTransport
/-- Equal generator values satisfy the same framed seam equations. -/
lemma framedSeamEquations_of_values_eq
    {F S V R K : Type} {arity : S → ℕ} [CommRing R] [Field K]
    (C : Diagram F S V arity) (φ : R →+* K)
    {v v' : (e : C.Generator) →
      (Matrix (Fin (C.generatorRank e)) (Fin (C.generatorRank e)) K)ˣ}
    (h : v = v')
    (hseam : ∀ s, FramedSeamEquation (D:=C) (g:=v) (φ:=φ) s) :
    ∀ s, FramedSeamEquation (D:=C) (g:=v') (φ:=φ) s := by
  cases h
  exact hseam

variable {F S V R K : Type} {arity : S → ℕ} [CommRing R] [Field K] [Algebra R K]
    (D : Diagram F S V arity) (q : S) [Finite V]
    (hproper : D.Proper) (hmax : ∀ f, D.rank f ≤ D.rank (D.ports.facet ⟨q,none⟩))
    (hg : 0 < D.genus (D.bandCutParent q))
    (P : D.Punctures R) (x : D.Solution P K)
    (b0 : Fin (D.boundaryCount (D.bandCutParent q)))
    (i0 : Fin (D.boundaryLength (D.bandCutParent q) b0))

theorem producedMarkedValues_allSeams_oai :
    D.ProducedMarkedSeamEquations q hproper hmax hg P x b0 i0 := by
  have hs := D.markedCut_allSeams q (D.producedCutSeed q hg P x b0)
    (D.producedCutJ q hg P x b0 i0) (D.producedCutBand q hg P x b0 i0)
    (MatrixIso.unit (D.producedCutT q hg P x b0 i0)) hproper hmax (algebraMap R K)
    (D.refinedMarkedHandles q (D.producedCutBand q hg P x b0 i0).shape rfl
      (D.producedCutBand q hg P x b0 i0).rowRanks
      (D.producedCutBand q hg P x b0 i0).colRanks hproper hmax
      (D.bandCutRetainedHandles q (D.producedCutSeed q hg P x b0)
        (D.bandCutHandleT q hg P x)))
    (D.producedCutSeed_namedSeam q hg P x b0)
  have hJ : rebaseUnit (D.seamRank q).symm
      (D.bandCutChosenJ q (algebraMap R K) (D.producedCutSeed q hg P x b0) b0 i0
        (D.bandCutHandleA q hg P x)) = D.producedCutJ q hg P x b0 i0 := rfl
  have hT : rebaseUnit (D.seamRank q).symm
      (D.bandCutChosenT q (algebraMap R K) (D.producedCutSeed q hg P x b0) b0 i0
        (D.bandCutHandleT q hg P x)) = D.producedCutT q hg P x b0 i0 := rfl
  have hmirror := D.bandCutMirror_rebase q (D.producedCutSeed q hg P x b0)
    (D.bandCutChosenJ q (algebraMap R K) (D.producedCutSeed q hg P x b0) b0 i0
      (D.bandCutHandleA q hg P x))
    (D.bandCutChosenT q (algebraMap R K) (D.producedCutSeed q hg P x b0) b0 i0
      (D.bandCutHandleT q hg P x))
  simp only [hJ,hT] at hmirror
  have hside := congrArg₂
    (fun (J M : (Matrix (Fin (D.rank (D.ports.facet ⟨q,none⟩)))
        (Fin (D.rank (D.ports.facet ⟨q,none⟩))) K)ˣ) =>
      D.refinedCutSideValues q (D.producedCutBand q hg P x b0 i0).shape rfl
        (D.producedCutBand q hg P x b0 i0).rowRanks
        (D.producedCutBand q hg P x b0 i0).colRanks
        (fun a => D.producedCutSeed q hg P x b0 (.side a)) J M) hJ hmirror
  have hv := congrArg
    (fun side : (D.refinedMarkedDiagram q (D.producedCutBand q hg P x b0 i0).shape rfl
      (D.producedCutBand q hg P x b0 i0).rowRanks
      (D.producedCutBand q hg P x b0 i0).colRanks hproper hmax).SideValues (R:=K) =>
      (D.refinedMarkedDiagram q (D.producedCutBand q hg P x b0 i0).shape rfl
      (D.producedCutBand q hg P x b0 i0).rowRanks
      (D.producedCutBand q hg P x b0 i0).colRanks hproper hmax).valuesFromPorts
        (D.markedCutFrames q (D.producedCutBand q hg P x b0 i0) hproper hmax
          (D.portFrame (D.producedCutSeed q hg P x b0))
          (MatrixIso.unit (D.producedCutT q hg P x b0 i0))) side
        (D.refinedMarkedHandles q (D.producedCutBand q hg P x b0 i0).shape rfl
          (D.producedCutBand q hg P x b0 i0).rowRanks
          (D.producedCutBand q hg P x b0 i0).colRanks hproper hmax
          (D.bandCutRetainedHandles q (D.producedCutSeed q hg P x b0)
            (D.bandCutHandleT q hg P x)))) hside
  unfold MarkedCutSeamFlag at hs
  have hc :=
    (D.refinedMarkedDiagram q (D.producedCutBand q hg P x b0 i0).shape rfl
      (D.producedCutBand q hg P x b0 i0).rowRanks
      (D.producedCutBand q hg P x b0 i0).colRanks hproper hmax).framedSeamEquations_of_values_eq
      (algebraMap R K) hv.symm hs
  unfold ProducedMarkedSeamEquations
  change ∀ s, FramedSeamEquation
    (D := D.producedMarkedDiagram q hproper hmax hg P x b0 i0)
    (φ := algebraMap R K) (g := D.producedMarkedValues q hproper hmax hg P x b0 i0) s
  exact hc

end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end

theorem solution : type_of% @OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.producedMarkedValues_allSeams_oai := @OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.producedMarkedValues_allSeams_oai
