-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.Check.fast_eq_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T02:56:30.557171+00:00
-- url     : https://prove2.me/submissions/7eb4b47d-9066-4e2c-b309-ac516c9ce173

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.GrindInstances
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
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_0a.hex_3d.Def_OAIQ852BL006

section
-- module Solutions.OAIQ852BL.Beal_Mordell_Fast
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
Optimizing the checker for the kernel. Inline it all (down to Nat
primitives) as a DAG, and prove equality by reflexivity. We do this
parametrically in the recursor to avoid reducing folds at
optimization/proof time.

Before inlining, insert cuts at layer boundaries. These are meant
to improve how much of the DAG gets rebuilt at each call. We retain
a function boundary (using a trivial identity fence) but break up
the form argument into its six naturals to enable more sharing.
-/

set_option autoImplicit false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Mordell.Check

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem quick_eq (r : Recursor) : quick (@r) = @checker ⟨@r⟩ := by delta Add.add CommMonoid.toMonoid Div.div HAdd.hAdd HDiv.hDiv HMod.hMod HMul.hMul HPow.hPow HShiftRight.hShiftRight HSub.hSub HXor.hXor Mod.mod Monoid.toNPow Mul.mul NPow.npow NPow.toPow Nat.instCommMonoid Nat.instDiv Nat.instMod Nat.instMonoid Nat.instShiftRight Nat.instXorOp NatPow.pow Neg.neg OAI.NumberTheory.Beal.Mordell.Check.Folds.natRec OAI.NumberTheory.Beal.Mordell.Check.Form.A OAI.NumberTheory.Beal.Mordell.Check.Form.B OAI.NumberTheory.Beal.Mordell.Check.Form.B2 OAI.NumberTheory.Beal.Mordell.Check.Form.C OAI.NumberTheory.Beal.Mordell.Check.Form.D OAI.NumberTheory.Beal.Mordell.Check.Form.F OAI.NumberTheory.Beal.Mordell.Check.Form.H OAI.NumberTheory.Beal.Mordell.Check.Form.T OAI.NumberTheory.Beal.Mordell.Check.Form.a OAI.NumberTheory.Beal.Mordell.Check.Form.angular OAI.NumberTheory.Beal.Mordell.Check.Form.b OAI.NumberTheory.Beal.Mordell.Check.Form.c OAI.NumberTheory.Beal.Mordell.Check.Form.d OAI.NumberTheory.Beal.Mordell.Check.Form.disc OAI.NumberTheory.Beal.Mordell.Check.Form.distance OAI.NumberTheory.Beal.Mordell.Check.Form.dot OAI.NumberTheory.Beal.Mordell.Check.Form.factor OAI.NumberTheory.Beal.Mordell.Check.Form.four OAI.NumberTheory.Beal.Mordell.Check.Form.good OAI.NumberTheory.Beal.Mordell.Check.Form.necessary OAI.NumberTheory.Beal.Mordell.Check.Form.radial OAI.NumberTheory.Beal.Mordell.Check.Form.score OAI.NumberTheory.Beal.Mordell.Check.Form.spread OAI.NumberTheory.Beal.Mordell.Check.Form.weight OAI.NumberTheory.Beal.Mordell.Check.Test OAI.NumberTheory.Beal.Mordell.Check.Vec.det OAI.NumberTheory.Beal.Mordell.Check.Vec.x OAI.NumberTheory.Beal.Mordell.Check.Vec.y OAI.NumberTheory.Beal.Mordell.Check.Z.abs OAI.NumberTheory.Beal.Mordell.Check.Z.even OAI.NumberTheory.Beal.Mordell.Check.Z.half OAI.NumberTheory.Beal.Mordell.Check.Z.instAdd OAI.NumberTheory.Beal.Mordell.Check.Z.instMul OAI.NumberTheory.Beal.Mordell.Check.Z.instNeg OAI.NumberTheory.Beal.Mordell.Check.Z.instOne OAI.NumberTheory.Beal.Mordell.Check.Z.instSub OAI.NumberTheory.Beal.Mordell.Check.Z.instZero OAI.NumberTheory.Beal.Mordell.Check.Z.le OAI.NumberTheory.Beal.Mordell.Check.Z.minus OAI.NumberTheory.Beal.Mordell.Check.Z.nat OAI.NumberTheory.Beal.Mordell.Check.Z.negative OAI.NumberTheory.Beal.Mordell.Check.Z.plus OAI.NumberTheory.Beal.Mordell.Check.Z.scale OAI.NumberTheory.Beal.Mordell.Check.Z.sq OAI.NumberTheory.Beal.Mordell.Check.Z.toNat OAI.NumberTheory.Beal.Mordell.Check.angle OAI.NumberTheory.Beal.Mordell.Check.bands OAI.NumberTheory.Beal.Mordell.Check.both OAI.NumberTheory.Beal.Mordell.Check.bound OAI.NumberTheory.Beal.Mordell.Check.branch OAI.NumberTheory.Beal.Mordell.Check.checker OAI.NumberTheory.Beal.Mordell.Check.digitB OAI.NumberTheory.Beal.Mordell.Check.digitC OAI.NumberTheory.Beal.Mordell.Check.digitD OAI.NumberTheory.Beal.Mordell.Check.digitLoop OAI.NumberTheory.Beal.Mordell.Check.done OAI.NumberTheory.Beal.Mordell.Check.endpoint OAI.NumberTheory.Beal.Mordell.Check.eq OAI.NumberTheory.Beal.Mordell.Check.exponents OAI.NumberTheory.Beal.Mordell.Check.field OAI.NumberTheory.Beal.Mordell.Check.form OAI.NumberTheory.Beal.Mordell.Check.ifNeeded OAI.NumberTheory.Beal.Mordell.Check.le OAI.NumberTheory.Beal.Mordell.Check.limitB OAI.NumberTheory.Beal.Mordell.Check.limitC OAI.NumberTheory.Beal.Mordell.Check.limitD OAI.NumberTheory.Beal.Mordell.Check.loop OAI.NumberTheory.Beal.Mordell.Check.lt OAI.NumberTheory.Beal.Mordell.Check.match9 OAI.NumberTheory.Beal.Mordell.Check.need OAI.NumberTheory.Beal.Mordell.Check.neg OAI.NumberTheory.Beal.Mordell.Check.offset OAI.NumberTheory.Beal.Mordell.Check.quick OAI.NumberTheory.Beal.Mordell.Check.reject OAI.NumberTheory.Beal.Mordell.Check.search OAI.NumberTheory.Beal.Mordell.Check.sieve OAI.NumberTheory.Beal.Mordell.Check.solve OAI.NumberTheory.Beal.Mordell.Check.vector OAI.NumberTheory.Beal.Mordell.gap OfNat.ofNat One.one One.toOfNat1 Pow.pow ShiftRight.shiftRight Sub.sub XorOp.xor Zero.toOfNat0 Zero.zero id inferInstance instAddNat instHAdd instHDiv instHMod instHMul instHPow instHShiftRightOfShiftRight instHSub instHXorOfXorOp instMulNat instNatPowNat instOfNatNat instPowNat instSubNat; (try dsimp only); try rfl

theorem fast_eq_q852_oai : fast = checker := quick_eq _

end OAI.NumberTheory.Beal.Mordell.Check
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.Check.fast_eq_q852_oai := @OAI.NumberTheory.Beal.Mordell.Check.fast_eq_q852_oai
