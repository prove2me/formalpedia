-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Klein.IsMap.h_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T01:56:07.740162+00:00
-- url     : https://prove2.me/submissions/6b7f1e0d-df7a-4057-ac11-d84c8f9a5615

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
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
import Mathlib.Data.Int.GCD
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Squarefree
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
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
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_45.hex_d1.Def_OAIQ852BL002
import Theorems.hex_47.hex_0a.Thm_OAI_NumberTheory_Beal_Klein_IsMap_M_q852
import Theorems.hex_a5.hex_b6.Thm_OAI_NumberTheory_Beal_Klein_IsMap_cross_q852

section
-- module Solutions.OAIQ852BL.Beal_Klein_Map
attribute [-instance] _root_.OAI.NumberTheory.Beal.Klein.Mat.instMonoid _root_.OAI.NumberTheory.Beal.Klein.Vec.instAddCommGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Ring operation preservation for shared Klein formulas

Since formulas work at the raw operation level, we can use these results also with
representations (not quotiented), for efficiency in checkers.
-/

section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Klein

variable {R S : Type}

variable [Zero R] [One R] [Add R] [Neg R] [Sub R] [Mul R] [Pow R ℕ] [NatCast R]
variable [Zero S] [One S] [Add S] [Neg S] [Sub S] [Mul S] [Pow S ℕ] [NatCast S]

namespace IsMap

variable {f : R → S} (H : IsMap f)
include H

lemma dot (x y : Vec R) : f (x.dot y) = (x.map f).dot (y.map f) := by
  simp only [Vec.dot, Vec.map, H.add, H.mul]

lemma det (x : Mat R) : f x.det = (x.map f).det := by
  simp only [Mat.det,H.dot,H.cross_q852,Mat.map]

lemma h_q852_oai (A : Form R) (v : Vec R) : f (A.h v) = (A.map f).h (v.map f) := by
  rw [Form.h, H.neg, H.det, H.M_q852, Form.h]

open InvData

end IsMap

end OAI.NumberTheory.Beal.Klein
end
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Klein.IsMap.h_q852_oai := @OAI.NumberTheory.Beal.Klein.IsMap.h_q852_oai
