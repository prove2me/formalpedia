-- Prove2me | solution 1 for OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.DisjointBranchProgram.program_runsIn_q684
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T20:58:21.316342+00:00
-- url     : https://prove2.me/submissions/c17b1190-f7a1-4862-97bc-ba6c0850bfc1

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.Partrec
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Int.Star
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Infinite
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
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_a8.hex_e7.Def_SubexponentialSAT
import Definitions.hex_3d.hex_a0.Def_OAIQ684E004

section
-- module Solutions.OAIQ684.SubexponentialSAT_Encoding
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.NegatedCoreProgram.unitCode_encodeNat _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.SubexpTautologyProgram.oppositePresent_encodeNat _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# An explicit binary encoding of finite CNF formulas

Numeric fields are unary on the binary alphabet: `n` is `n` true bits and
one false bit. Lists use an explicit escape frame, and both levels of finite
sets are sorted before encoding. No enumeration of semantic truth values or
noncomputable choice participates in the encoding.
-/

namespace SubexponentialSAT.Encoding

theorem encodeNat_injective : Function.Injective encodeNat := by
  intro n m h
  have hr := congrArg (fun bits => readNat (bits ++ [])) h
  simpa using hr

end SubexponentialSAT.Encoding

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_Computation
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Measured machine execution for the candidate SAT theorem

The definitions here use the transition semantics of mathlib's finite TM2 machines.
A bound is accompanied by an actual execution certificate; no cost is assigned to
an arbitrary mathematical function. TM2 counts executions of finite statements.
Each fixed statement contains finitely many primitive stack operations.
-/

namespace SubexponentialSAT.Computation

universe u v w

namespace Trace

variable {α : Type u} {step : α → Option α} {n m : ℕ} {a b c : α}

theorem iterate (h : Trace step n a b) :
    (fun s : Option α => s.bind step)^[n] (some a) = some b := by
  induction h with
  | refl => rfl
  | cons hs ht ih =>
      simpa only [Function.iterate_succ_apply, Option.bind_some, hs] using ih

theorem of_iterate
    (h : (fun s : Option α => s.bind step)^[n] (some a) = some b) :
    Trace step n a b := by
  induction n generalizing a with
  | zero =>
      simp only [Function.iterate_zero_apply, Option.some.injEq] at h
      subst b
      exact .refl a
  | succ n ih =>
      cases hs : step a with
      | none =>
          have hn :
              (fun s : Option α => s.bind step)^[n] none = none :=
            Function.iterate_fixed rfl n
          simp only [Function.iterate_succ_apply, Option.bind_some, hs, hn] at h
          cases h
      | some a' =>
          apply Trace.cons hs
          apply ih
          simpa only [Function.iterate_succ_apply, Option.bind_some, hs] using h

theorem trans (h₁ : Trace step n a b) (h₂ : Trace step m b c) :
    Trace step (n + m) a c := by
  apply of_iterate
  rw [Nat.add_comm, Function.iterate_add_apply, h₁.iterate, h₂.iterate]

end Trace

end SubexponentialSAT.Computation

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_BitProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.embedCfg_id _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.embedCfg_register _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.embedCfg_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.link_initial _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.link_terminal _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.compiled_exit _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.compiled_site _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.addService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.doneExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.errorExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.mulService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushService_halt _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code0 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code1 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code2 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code3 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code4 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-! A first-order finite program language. Unbounded data lives only in Boolean
stacks; every register is one bit and all control labels are fixed finite data. -/

namespace SubexponentialSAT.BitProgram

theorem step_code {r s l : ℕ} (p : Program r s l) (c : Cfg r s l)
    (label : Fin l) (instr : Instr r s l) (hp : c.pc = some label)
    (hc : p.code label = instr) : step p c = some (execInstr instr c) := by
  simp [step, hp, hc]

theorem readRegs_value {r : ℕ} (regs : Fin r → Bool)
    (value present : Fin r) (top : Option Bool) (h : value ≠ present) :
    readRegs regs value present top value = top.getD false := by
  simp [readRegs, h]

end SubexponentialSAT.BitProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ProgramLinking
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.compiled_exit _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.compiled_site _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.addService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.doneExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.errorExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.mulService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushService_halt _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code0 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code1 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code2 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code3 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code4 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Finite program relocation and linking

Every linked block is an instruction table inside one finite program.  A block's
halt can be replaced by a jump to a caller-specified continuation.  The proofs
below transfer actual instruction traces, including that final instruction, and
preserve all ambient registers and stacks outside the block's assigned ports.

The finite sizes and maps are fixed when the linked program is constructed; they
do not inspect the unbounded input stacks.
-/

namespace SubexponentialSAT.ProgramLinking

open BitProgram

variable {r s l R S L : ℕ}

theorem extend_update {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (g : α → γ) (base : β → γ)
    (a : α) (value : γ) :
    Function.extend f (Function.update g a value) base =
      Function.update (Function.extend f g base) (f a) value := by
  classical
  funext b
  by_cases hb : ∃ a, f a = b
  · obtain ⟨x, rfl⟩ := hb
    simp only [hf.extend_apply, Function.update_apply, hf.eq_iff]
  · have hne : b ≠ f a := by
      intro h
      exact hb ⟨a, h.symm⟩
    simp only [Function.extend_apply' _ _ _ hb, Function.update_of_ne hne]

theorem embedCfg_register_frame (register : Fin r → Fin R)
    (stack : Fin s → Fin S) (label : Fin l → Fin L)
    (returnPc : Option (Fin L)) (frame : Cfg R S L) (c : Cfg r s l)
    (a : Fin R) (ha : ¬ ∃ b, register b = a) :
    (embedCfg register stack label returnPc frame c).regs a = frame.regs a :=
  Function.extend_apply' _ _ _ ha

theorem embedCfg_stack_frame (register : Fin r → Fin R)
    (stack : Fin s → Fin S) (label : Fin l → Fin L)
    (returnPc : Option (Fin L)) (frame : Cfg R S L) (c : Cfg r s l)
    (a : Fin S) (ha : ¬ ∃ b, stack b = a) :
    (embedCfg register stack label returnPc frame c).stacks a = frame.stacks a :=
  Function.extend_apply' _ _ _ ha

/-- Relocation commutes with every instruction, even when read value/presence
registers alias.  Injective port maps preserve exactly the source aliases. -/
theorem execInstr_relocate (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (label : Fin l → Fin L) (returnPc : Option (Fin L)) (frame : Cfg R S L)
    (hregister : Function.Injective register) (hstack : Function.Injective stack)
    (instr : Instr r s l) (c : Cfg r s l) :
    execInstr (relocateInstr register stack label returnPc instr)
        (embedCfg register stack label returnPc frame c) =
      embedCfg register stack label returnPc frame (execInstr instr c) := by
  cases instr <;> cases returnPc <;>
    simp [relocateInstr, execInstr, embedCfg, relocatePc, readRegs,
      hregister.extend_apply, hstack.extend_apply,
      extend_update hregister, extend_update hstack, apply_ite]
  all_goals split <;> simp_all

theorem relocate_step_at (p : Program r s l) (q : Program R S L)
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (label : Fin l → Fin L) (returnPc : Option (Fin L)) (frame : Cfg R S L)
    (hregister : Function.Injective register) (hstack : Function.Injective stack)
    {c c' : Cfg r s l}
    (hcode : ∀ pc, c.pc = some pc →
      q.code (label pc) = relocateInstr register stack label returnPc (p.code pc))
    (hstep : step p c = some c') :
    step q (embedCfg register stack label returnPc frame c) =
      some (embedCfg register stack label returnPc frame c') := by
  cases hpc : c.pc with
  | none => simp [step, hpc] at hstep
  | some pc =>
      have hc' : execInstr (p.code pc) c = c' := by
        simpa [step, hpc] using hstep
      simp only [step, embedCfg, hpc, relocatePc, Option.map_some]
      rw [hcode pc hpc]
      change some (execInstr (relocateInstr register stack label returnPc (p.code pc))
        (embedCfg register stack label returnPc frame c)) = _
      rw [execInstr_relocate register stack label returnPc frame hregister hstack, hc']
      rfl

theorem relocate_step (p : Program r s l) (q : Program R S L)
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (label : Fin l → Fin L) (returnPc : Option (Fin L)) (frame : Cfg R S L)
    (hregister : Function.Injective register) (hstack : Function.Injective stack)
    (hcode : CodeEmbedding p q register stack label returnPc)
    {c c' : Cfg r s l} (hstep : step p c = some c') :
    step q (embedCfg register stack label returnPc frame c) =
      some (embedCfg register stack label returnPc frame c') :=
  relocate_step_at p q register stack label returnPc frame hregister hstack
    (fun pc _ => hcode pc) hstep

/-- Complete block traces transfer with exactly the same number of steps.
In particular a source halt is the target's actual return-jump instruction. -/
theorem relocate_trace (p : Program r s l) (q : Program R S L)
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (label : Fin l → Fin L) (returnPc : Option (Fin L)) (frame : Cfg R S L)
    (hregister : Function.Injective register) (hstack : Function.Injective stack)
    (hcode : CodeEmbedding p q register stack label returnPc)
    {steps : ℕ} {c c' : Cfg r s l} (htrace : Trace p steps c c') :
    Trace q steps (embedCfg register stack label returnPc frame c)
      (embedCfg register stack label returnPc frame c') := by
  induction htrace with
  | refl c => exact .refl _
  | cons hs ht ih =>
      exact .cons
        (relocate_step p q register stack label returnPc frame hregister hstack hcode hs) ih

theorem liftProgram_trace (p : Program r s l) (register : Fin r → Fin R)
    (stack : Fin s → Fin S) (frame : Cfg R S l)
    (hregister : Function.Injective register) (hstack : Function.Injective stack)
    {n : ℕ} {a b : Cfg r s l} (h : Trace p n a b) :
    Trace (liftProgram p register stack) n
      (embedCfg register stack id none frame a) (embedCfg register stack id none frame b) :=
  relocate_trace p _ register stack id none frame hregister hstack (fun _ => rfl) h

/-! ## Concrete disjoint linking -/

end SubexponentialSAT.ProgramLinking

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_StackRoutines
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.embedCfg_id _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.embedCfg_register _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.embedCfg_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.link_initial _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.link_terminal _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.compiled_exit _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.compiled_site _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.addService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.doneExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.errorExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.mulService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushService_halt _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code0 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code1 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code2 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code3 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code4 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Fixed-alphabet stack routines

This module records stack-state transformations and proves instruction traces
for concrete programs over Boolean stacks. The number of symbols in a stack is
runtime data; no growing alphabet is used.
-/

namespace SubexponentialSAT.StackRoutines

universe u

open BitProgram

theorem readRegs_reset {r : ℕ} (regs : Fin r → Bool) (value present : Fin r)
    (top : Option Bool) :
    readRegs (readRegs regs value present top) value present none =
      readRegs regs value present none := by
  funext j
  by_cases hp : j = present
  · subst j; simp [readRegs]
  · by_cases hv : j = value
    · subst j; simp [readRegs, hp]
    · simp [readRegs, hp, hv]

/-- Exact execution of the two-instruction clear loop. Local code equations
allow the routine to be placed inside any finite caller program. -/
theorem clear_trace_aux {r s l : ℕ} (p : Program r s l)
    (src : Fin s) (value present : Fin r) (loop check exit : Fin l)
    (hloop : p.code loop = .pop src value present check)
    (hcheck : p.code check = .branch present loop exit)
    (xs : List Bool) (regs : Fin r → Bool) (stk : Stacks (Fin s))
    (hxs : stk src = xs) :
    Trace p (2 * xs.length + 2) ⟨some loop, regs, stk⟩
      (clearResult exit src value present regs stk) := by
  induction xs generalizing regs stk with
  | nil =>
      refine .cons (b := ⟨some check, readRegs regs value present none,
        clearStacks src stk⟩) ?_ ?_
      · simp [step, hloop, execInstr, hxs, clearStacks]
      · refine .cons (b := clearResult exit src value present regs stk) ?_ (.refl _)
        simp [step, hcheck, execInstr, readRegs_present, clearResult]
  | cons a xs ih =>
      let regs' := readRegs regs value present (some a)
      let stk' := Function.update stk src xs
      have hxs' : stk' src = xs := by simp [stk']
      have ht := ih regs' stk' hxs'
      have ht' : Trace p (2 * xs.length + 2) ⟨some loop, regs', stk'⟩
          (clearResult exit src value present regs stk) := by
        simpa only [clearResult, regs', readRegs_reset, stk', clearStacks,
          Function.update_idem] using ht
      have total : Trace p (2 * xs.length + 2 + 1 + 1) ⟨some loop, regs, stk⟩
          (clearResult exit src value present regs stk) := by
        refine .cons (b := ⟨some check, regs', stk'⟩) ?_ ?_
        · simp [step, hloop, execInstr, hxs, regs', stk']
        · refine .cons (b := ⟨some loop, regs', stk'⟩) ?_ ht'
          simp [step, hcheck, execInstr, regs', readRegs_present]
      simpa only [List.length_cons, Nat.mul_add, Nat.mul_one, Nat.add_assoc] using total

theorem clear_trace {r s l : ℕ} (p : Program r s l)
    (src : Fin s) (value present : Fin r) (loop check exit : Fin l)
    (hloop : p.code loop = .pop src value present check)
    (hcheck : p.code check = .branch present loop exit)
    (regs : Fin r → Bool) (stk : Stacks (Fin s)) :
    Trace p (2 * (stk src).length + 2) ⟨some loop, regs, stk⟩
      (clearResult exit src value present regs stk) :=
  clear_trace_aux p src value present loop check exit hloop hcheck _ regs stk rfl

theorem clearProgram_trace {r s : ℕ} (src : Fin s) (value present : Fin r)
    (regs : Fin r → Bool) (stk : Stacks (Fin s)) :
    Trace (clearProgram src value present) (2 * (stk src).length + 2)
      ⟨some 0, regs, stk⟩ (clearResult 2 src value present regs stk) :=
  clear_trace _ src value present 0 1 2 rfl rfl regs stk

theorem transferStacks_cons_step {S : Type u} [DecidableEq S]
    (src dst : S) (stk : Stacks S) (a : Bool) (xs : List Bool)
    (hsd : src ≠ dst) (hxs : stk src = a :: xs) :
    transferStacks src dst
        (Function.update (Function.update stk src xs) dst (a :: stk dst)) =
      transferStacks src dst stk := by
  funext j
  by_cases hd : j = dst
  · subst j
    simp [transferStacks, hsd, hxs, List.reverse_cons, List.append_assoc]
  · by_cases hs : j = src
    · subst j
      simp [transferStacks, hsd ]
    · simp [transferStacks, hs, hd]

/-- A concrete transfer loop, with one pop, one branch, and one push per bit.
The final empty read and branch account for the additional two transitions. -/
theorem transfer_trace_aux {r s l : ℕ} (p : Program r s l)
    (src dst : Fin s) (value present : Fin r) (loop check put exit : Fin l)
    (hsd : src ≠ dst) (hvp : value ≠ present)
    (hloop : p.code loop = .pop src value present check)
    (hcheck : p.code check = .branch present put exit)
    (hput : p.code put = .push dst value loop)
    (xs : List Bool) (regs : Fin r → Bool) (stk : Stacks (Fin s))
    (hxs : stk src = xs) :
    Trace p (3 * xs.length + 2) ⟨some loop, regs, stk⟩
      (transferResult exit src dst value present regs stk) := by
  induction xs generalizing regs stk with
  | nil =>
      have hst : transferStacks src dst stk = Function.update stk src [] := by
        funext j
        by_cases hd : j = dst
        · subst j; simp [transferStacks, hxs, hsd.symm]
        · simp [transferStacks, hd]
      refine .cons (b := ⟨some check, readRegs regs value present none,
        Function.update stk src []⟩) ?_ ?_
      · simp [step, hloop, execInstr, hxs]
      · refine .cons (b := transferResult exit src dst value present regs stk) ?_ (.refl _)
        simp [step, hcheck, execInstr, transferResult, hst, readRegs_present]
  | cons a xs ih =>
      let regs' := readRegs regs value present (some a)
      let stk₁ := Function.update stk src xs
      let stk₂ := Function.update stk₁ dst (a :: stk dst)
      have hxs' : stk₂ src = xs := by simp [stk₂, stk₁, hsd]
      have ht := ih regs' stk₂ hxs'
      have hst : transferStacks src dst stk₂ = transferStacks src dst stk :=
        transferStacks_cons_step src dst stk a xs hsd hxs
      have ht' : Trace p (3 * xs.length + 2) ⟨some loop, regs', stk₂⟩
          (transferResult exit src dst value present regs stk) := by
        simpa only [transferResult, regs', readRegs_reset, hst] using ht
      have total : Trace p (3 * xs.length + 2 + 1 + 1 + 1) ⟨some loop, regs, stk⟩
          (transferResult exit src dst value present regs stk) := by
        refine .cons (b := ⟨some check, regs', stk₁⟩) ?_ ?_
        · simp [step, hloop, execInstr, hxs, regs', stk₁]
        · refine .cons (b := ⟨some put, regs', stk₁⟩) ?_ ?_
          · simp [step, hcheck, execInstr, regs', readRegs_present]
          · refine .cons (b := ⟨some loop, regs', stk₂⟩) ?_ ht'
            simp [step, hput, execInstr, regs', stk₂, stk₁,
              readRegs_value, hvp, hsd.symm]
      simpa only [List.length_cons, Nat.mul_add, Nat.mul_one, Nat.add_assoc] using total

theorem transfer_trace {r s l : ℕ} (p : Program r s l)
    (src dst : Fin s) (value present : Fin r) (loop check put exit : Fin l)
    (hsd : src ≠ dst) (hvp : value ≠ present)
    (hloop : p.code loop = .pop src value present check)
    (hcheck : p.code check = .branch present put exit)
    (hput : p.code put = .push dst value loop)
    (regs : Fin r → Bool) (stk : Stacks (Fin s)) :
    Trace p (3 * (stk src).length + 2) ⟨some loop, regs, stk⟩
      (transferResult exit src dst value present regs stk) :=
  transfer_trace_aux p src dst value present loop check put exit hsd hvp
    hloop hcheck hput _ regs stk rfl

theorem transferProgram_trace {r s : ℕ} (src dst : Fin s) (value present : Fin r)
    (hsd : src ≠ dst) (hvp : value ≠ present)
    (regs : Fin r → Bool) (stk : Stacks (Fin s)) :
    Trace (transferProgram src dst value present) (3 * (stk src).length + 2)
      ⟨some 0, regs, stk⟩ (transferResult 3 src dst value present regs stk) :=
  transfer_trace _ src dst value present 0 1 2 3 hsd hvp rfl rfl rfl regs stk

theorem fanoutStacks_cons_step {S : Type u} [DecidableEq S]
    (src dst₁ dst₂ : S) (stk : Stacks S) (a : Bool) (xs : List Bool)
    (h₁ : src ≠ dst₁) (h₂ : src ≠ dst₂) (h₁₂ : dst₁ ≠ dst₂)
    (hxs : stk src = a :: xs) :
    fanoutStacks src dst₁ dst₂
        (Function.update
          (Function.update (Function.update stk src xs) dst₁ (a :: stk dst₁))
          dst₂ (a :: stk dst₂)) =
      fanoutStacks src dst₁ dst₂ stk := by
  funext j
  by_cases hj₂ : j = dst₂
  · subst j
    simp [fanoutStacks, h₁, h₂, h₁₂,
      hxs, List.reverse_cons, List.append_assoc]
  · by_cases hj₁ : j = dst₁
    · subst j
      simp [fanoutStacks, h₁, h₂, h₁₂,
        hxs, List.reverse_cons, List.append_assoc]
    · by_cases hjs : j = src
      · subst j
        simp [fanoutStacks, h₁, h₂, h₁₂]
      · simp [fanoutStacks, hj₁, hj₂, hjs]

/-- Pop one source and push its bits onto two destinations, using four actual
instructions per nonempty iteration. -/
theorem fanout_trace_aux {r s l : ℕ} (p : Program r s l)
    (src dst₁ dst₂ : Fin s) (value present : Fin r)
    (loop check put₁ put₂ exit : Fin l)
    (h₁ : src ≠ dst₁) (h₂ : src ≠ dst₂) (h₁₂ : dst₁ ≠ dst₂) (hvp : value ≠ present)
    (hloop : p.code loop = .pop src value present check)
    (hcheck : p.code check = .branch present put₁ exit)
    (hput₁ : p.code put₁ = .push dst₁ value put₂)
    (hput₂ : p.code put₂ = .push dst₂ value loop)
    (xs : List Bool) (regs : Fin r → Bool) (stk : Stacks (Fin s))
    (hxs : stk src = xs) :
    Trace p (4 * xs.length + 2) ⟨some loop, regs, stk⟩
      (fanoutResult exit src dst₁ dst₂ value present regs stk) := by
  induction xs generalizing regs stk with
  | nil =>
      have hst : fanoutStacks src dst₁ dst₂ stk = Function.update stk src [] := by
        funext j
        by_cases hj₂ : j = dst₂
        · subst j; simp [fanoutStacks, hxs, h₂.symm]
        · by_cases hj₁ : j = dst₁
          · subst j; simp [fanoutStacks, hxs, h₁.symm, h₁₂]
          · simp [fanoutStacks, hj₁, hj₂]
      refine .cons (b := ⟨some check, readRegs regs value present none,
        Function.update stk src []⟩) ?_ ?_
      · simp [step, hloop, execInstr, hxs]
      · refine .cons (b := fanoutResult exit src dst₁ dst₂ value present regs stk)
          ?_ (.refl _)
        simp [step, hcheck, execInstr, fanoutResult, hst, readRegs_present]
  | cons a xs ih =>
      let regs' := readRegs regs value present (some a)
      let stk₁ := Function.update stk src xs
      let stk₂ := Function.update stk₁ dst₁ (a :: stk dst₁)
      let stk₃ := Function.update stk₂ dst₂ (a :: stk dst₂)
      have hxs' : stk₃ src = xs := by simp [stk₃, stk₂, stk₁, h₁, h₂]
      have ht := ih regs' stk₃ hxs'
      have hst : fanoutStacks src dst₁ dst₂ stk₃ = fanoutStacks src dst₁ dst₂ stk :=
        fanoutStacks_cons_step src dst₁ dst₂ stk a xs h₁ h₂ h₁₂ hxs
      have ht' : Trace p (4 * xs.length + 2) ⟨some loop, regs', stk₃⟩
          (fanoutResult exit src dst₁ dst₂ value present regs stk) := by
        simpa only [fanoutResult, regs', readRegs_reset, hst] using ht
      have total : Trace p (4 * xs.length + 2 + 1 + 1 + 1 + 1) ⟨some loop, regs, stk⟩
          (fanoutResult exit src dst₁ dst₂ value present regs stk) := by
        refine .cons (b := ⟨some check, regs', stk₁⟩) ?_ ?_
        · simp [step, hloop, execInstr, hxs, regs', stk₁]
        · refine .cons (b := ⟨some put₁, regs', stk₁⟩) ?_ ?_
          · simp [step, hcheck, execInstr, regs', readRegs_present]
          · refine .cons (b := ⟨some put₂, regs', stk₂⟩) ?_ ?_
            · simp [step, hput₁, execInstr, regs', stk₂, stk₁,
                readRegs_value, hvp, h₁.symm]
            · refine .cons (b := ⟨some loop, regs', stk₃⟩) ?_ ht'
              simp [step, hput₂, execInstr, regs', stk₃, stk₂, stk₁,
                readRegs_value, hvp, h₂.symm, h₁₂.symm]
      simpa only [List.length_cons, Nat.mul_add, Nat.mul_one, Nat.add_assoc] using total

theorem fanout_trace {r s l : ℕ} (p : Program r s l)
    (src dst₁ dst₂ : Fin s) (value present : Fin r)
    (loop check put₁ put₂ exit : Fin l)
    (h₁ : src ≠ dst₁) (h₂ : src ≠ dst₂) (h₁₂ : dst₁ ≠ dst₂) (hvp : value ≠ present)
    (hloop : p.code loop = .pop src value present check)
    (hcheck : p.code check = .branch present put₁ exit)
    (hput₁ : p.code put₁ = .push dst₁ value put₂)
    (hput₂ : p.code put₂ = .push dst₂ value loop)
    (regs : Fin r → Bool) (stk : Stacks (Fin s)) :
    Trace p (4 * (stk src).length + 2) ⟨some loop, regs, stk⟩
      (fanoutResult exit src dst₁ dst₂ value present regs stk) :=
  fanout_trace_aux p src dst₁ dst₂ value present loop check put₁ put₂ exit
    h₁ h₂ h₁₂ hvp hloop hcheck hput₁ hput₂ _ regs stk rfl

theorem fanout_after_transfer_eq_copy {S : Type u} [DecidableEq S]
    (src dst tmp : S) (stk : Stacks S)
    (hsd : src ≠ dst) (hst : src ≠ tmp) (htd : tmp ≠ dst) (htmp : stk tmp = []) :
    fanoutStacks tmp src dst (transferStacks src tmp stk) = copyStacks src dst stk := by
  funext j
  by_cases hd : j = dst
  · subst j
    simp [fanoutStacks, transferStacks, copyStacks, hst,
      hsd.symm, htd.symm, htmp]
  · by_cases hs : j = src
    · subst j
      simp [fanoutStacks, transferStacks, copyStacks, hsd, hst,
        hsd.symm, htd.symm, htmp]
    · by_cases ht : j = tmp
      · subst j
        simp [fanoutStacks, transferStacks, copyStacks, hst, htd,
          hsd.symm, hst.symm, htd.symm, htmp]
      · simp [fanoutStacks, transferStacks, copyStacks, hd, hs, ht]

/-- Preserving copy through one initially empty temporary stack. The source is
restored; its original word is prefixed in forward order to the destination. -/
theorem copy_trace {r s l : ℕ} (p : Program r s l)
    (src dst tmp : Fin s) (value present : Fin r)
    (moveLoop moveCheck movePut copyLoop copyCheck copyPut₁ copyPut₂ exit : Fin l)
    (hsd : src ≠ dst) (hst : src ≠ tmp) (htd : tmp ≠ dst) (hvp : value ≠ present)
    (hm₀ : p.code moveLoop = .pop src value present moveCheck)
    (hm₁ : p.code moveCheck = .branch present movePut copyLoop)
    (hm₂ : p.code movePut = .push tmp value moveLoop)
    (hc₀ : p.code copyLoop = .pop tmp value present copyCheck)
    (hc₁ : p.code copyCheck = .branch present copyPut₁ exit)
    (hc₂ : p.code copyPut₁ = .push src value copyPut₂)
    (hc₃ : p.code copyPut₂ = .push dst value copyLoop)
    (regs : Fin r → Bool) (stk : Stacks (Fin s)) (htmp : stk tmp = []) :
    Trace p (7 * (stk src).length + 4) ⟨some moveLoop, regs, stk⟩
      (copyResult exit src dst value present regs stk) := by
  have move := transfer_trace p src tmp value present moveLoop moveCheck movePut copyLoop
    hst hvp hm₀ hm₁ hm₂ regs stk
  have copy := fanout_trace p tmp src dst value present copyLoop copyCheck copyPut₁ copyPut₂ exit
    hst.symm htd hsd hvp hc₀ hc₁ hc₂ hc₃ (readRegs regs value present none)
    (transferStacks src tmp stk)
  have hlen : (transferStacks src tmp stk tmp).length = (stk src).length := by
    simp [transferStacks, htmp]
  have hfinal := fanout_after_transfer_eq_copy src dst tmp stk hsd hst htd htmp
  have copy' : Trace p (4 * (stk src).length + 2)
      (transferResult copyLoop src tmp value present regs stk)
      (copyResult exit src dst value present regs stk) := by
    simpa only [hlen, transferResult, fanoutResult, copyResult, readRegs_reset, hfinal] using copy
  have total := move.trans copy'
  convert total using 1 <;> first | (with_reducible_and_instances rfl) | (omega)

theorem copyProgram_trace {r s : ℕ} (src dst tmp : Fin s) (value present : Fin r)
    (hsd : src ≠ dst) (hst : src ≠ tmp) (htd : tmp ≠ dst) (hvp : value ≠ present)
    (regs : Fin r → Bool) (stk : Stacks (Fin s)) (htmp : stk tmp = []) :
    Trace (copyProgram src dst tmp value present) (7 * (stk src).length + 4)
      ⟨some 0, regs, stk⟩ (copyResult 7 src dst value present regs stk) :=
  copy_trace _ src dst tmp value present 0 1 2 3 4 5 6 7 hsd hst htd hvp
    rfl rfl rfl rfl rfl rfl rfl regs stk htmp

theorem three_transfers_eq_reverse {S : Type u} [DecidableEq S]
    (src tmp₁ tmp₂ : S) (stk : Stacks S)
    (h₁ : src ≠ tmp₁) (h₂ : src ≠ tmp₂) (h₁₂ : tmp₁ ≠ tmp₂)
    (htmp₁ : stk tmp₁ = []) (htmp₂ : stk tmp₂ = []) :
    transferStacks tmp₂ src (transferStacks tmp₁ tmp₂ (transferStacks src tmp₁ stk)) =
      reverseStacks src stk := by
  funext j
  by_cases hs : j = src
  · subst j
    simp [transferStacks, reverseStacks, h₁, h₂, h₂.symm, h₁₂.symm,
      htmp₁, htmp₂]
  · by_cases ht₁ : j = tmp₁
    · subst j
      simp [transferStacks, reverseStacks, h₁, h₂, h₁₂, h₁.symm, h₂.symm, h₁₂.symm,
        htmp₁, htmp₂]
    · by_cases ht₂ : j = tmp₂
      · subst j
        simp [transferStacks, reverseStacks, h₁, h₂, h₂.symm, h₁₂.symm,
          htmp₁, htmp₂]
      · simp [transferStacks, reverseStacks, hs, ht₁, ht₂]

theorem reverseProgram_trace {r s : ℕ} (src tmp₁ tmp₂ : Fin s) (value present : Fin r)
    (h₁ : src ≠ tmp₁) (h₂ : src ≠ tmp₂) (h₁₂ : tmp₁ ≠ tmp₂) (hvp : value ≠ present)
    (regs : Fin r → Bool) (stk : Stacks (Fin s))
    (htmp₁ : stk tmp₁ = []) (htmp₂ : stk tmp₂ = []) :
    Trace (reverseProgram src tmp₁ tmp₂ value present) (9 * (stk src).length + 6)
      ⟨some 0, regs, stk⟩ (reverseResult 9 src value present regs stk) := by
  let p := reverseProgram src tmp₁ tmp₂ value present
  let regs₁ := readRegs regs value present none
  let regs₂ := readRegs regs₁ value present none
  let stk₁ := transferStacks src tmp₁ stk
  let stk₂ := transferStacks tmp₁ tmp₂ stk₁
  have t₁ := transfer_trace p src tmp₁ value present 0 1 2 3 h₁ hvp
    rfl rfl rfl regs stk
  have t₂ := transfer_trace p tmp₁ tmp₂ value present 3 4 5 6 h₁₂ hvp
    rfl rfl rfl regs₁ stk₁
  have t₃ := transfer_trace p tmp₂ src value present 6 7 8 9 h₂.symm hvp
    rfl rfl rfl regs₂ stk₂
  have hlen₁ : (stk₁ tmp₁).length = (stk src).length := by
    simp [stk₁, transferStacks, htmp₁]
  have hlen₂ : (stk₂ tmp₂).length = (stk src).length := by
    simp [stk₂, stk₁, transferStacks, h₁₂.symm, h₂.symm, htmp₁, htmp₂]
  have hfinal := three_transfers_eq_reverse src tmp₁ tmp₂ stk h₁ h₂ h₁₂ htmp₁ htmp₂
  have total := (t₁.trans t₂).trans t₃
  have total' : Trace p
      ((3 * (stk src).length + 2 + (3 * (stk src).length + 2)) +
        (3 * (stk src).length + 2))
      ⟨some 0, regs, stk⟩ (reverseResult 9 src value present regs stk) := by
    simpa only [hlen₁, hlen₂, transferResult, reverseResult, regs₂, regs₁,
      readRegs_reset, stk₂, stk₁, hfinal] using total
  convert total' using 1 <;> first | (with_reducible_and_instances rfl) | (omega)

/-- A routine boundary can be turned into a terminating execution by executing
the caller's halt instruction, with exactly one additional transition. -/
theorem halt_after_trace {r s l : ℕ} (p : Program r s l) {n : ℕ}
    {start finish : Cfg r s l} (h : Trace p n start finish) (label : Fin l)
    (hpc : finish.pc = some label) (hcode : p.code label = .halt) :
    Trace p (n + 1) start {finish with pc := none} :=
  h.trans (.cons (step_code p finish label .halt hpc hcode) (.refl _))

end SubexponentialSAT.StackRoutines

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ParserProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.compiled_exit _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.compiled_site _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.addService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.doneExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.errorExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.mulService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushService_halt _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code0 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code1 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code2 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code3 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code4 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Fixed-control parsers for the canonical formula encoding

These programs operate on two Boolean stacks and two Boolean registers.
Stack 0 is input; stack 1 accumulates output. Register 0 holds the last data
bit and register 1 records whether the last pop succeeded. Thus register 1
is true on successful delimiter termination and false on malformed input.
All stated running times count actual `BitProgram.step` transitions.
-/

namespace SubexponentialSAT.ParserProgram

open SubexponentialSAT.BitProgram

theorem frame_pop_tag (b v p : Bool) (input output : List Bool) :
    step frameProgram (cfg (some 0) v p (b :: input) output) =
      some (cfg (some 1) b true input output) := by
  simp [step, cfg, execInstr, readRegs]

theorem frame_present_tag (v : Bool) (input output : List Bool) :
    step frameProgram (cfg (some 1) v true input output) =
      some (cfg (some 2) v true input output) := by
  simp [step, cfg, execInstr]

theorem frame_true_tag (input output : List Bool) :
    step frameProgram (cfg (some 2) true true input output) =
      some (cfg (some 3) true true input output) := by
  simp [step, cfg, execInstr]

theorem frame_pop_data (b v p : Bool) (input output : List Bool) :
    step frameProgram (cfg (some 3) v p (b :: input) output) =
      some (cfg (some 4) b true input output) := by
  simp [step, cfg, execInstr, readRegs]

theorem frame_present_data (v : Bool) (input output : List Bool) :
    step frameProgram (cfg (some 4) v true input output) =
      some (cfg (some 5) v true input output) := by
  simp [step, cfg, execInstr]

theorem frame_push (b : Bool) (input output : List Bool) :
    step frameProgram (cfg (some 5) b true input output) =
      some (cfg (some 0) b true input (b :: output)) := by
  simp [step, cfg, execInstr]

theorem frame_false_tag (input output : List Bool) :
    step frameProgram (cfg (some 2) false true input output) =
      some (cfg (some 6) false true input output) := by
  simp [step, cfg, execInstr]

theorem frame_halt (v p : Bool) (input output : List Bool) :
    step frameProgram (cfg (some 6) v p input output) =
      some (cfg none v p input output) := by
  simp [step, cfg, execInstr]

theorem frame_cycle (b v p : Bool) (input output : List Bool) :
    Trace frameProgram 6 (cfg (some 0) v p (true :: b :: input) output)
      (cfg (some 0) b true input (b :: output)) :=
  .cons (frame_pop_tag true v p (b :: input) output)
    (.cons (frame_present_tag true (b :: input) output)
      (.cons (frame_true_tag (b :: input) output)
        (.cons (frame_pop_data b true true input output)
          (.cons (frame_present_data b input output)
            (.cons (frame_push b input output) (.refl _))))))

theorem frame_finish (v p : Bool) (input output : List Bool) :
    Trace frameProgram 4 (cfg (some 0) v p (false :: input) output)
      (cfg none false true input output) :=
  .cons (frame_pop_tag false v p input output)
    (.cons (frame_present_tag false input output)
      (.cons (frame_false_tag input output)
        (.cons (frame_halt false true input output) (.refl _))))

/-- Exact measured execution of the actual parser, preserving the unused suffix. -/
theorem frame_trace (bits rest output : List Bool) (v p : Bool) :
    Trace frameProgram (6 * bits.length + 4)
      (cfg (some 0) v p (Encoding.frame bits ++ rest) output)
      (cfg none false true rest (bits.reverse ++ output)) := by
  induction bits generalizing output v p with
  | nil => simpa [Encoding.frame_nil] using frame_finish v p rest output
  | cons b bits ih =>
      have h := (frame_cycle b v p (Encoding.frame bits ++ rest) output).trans
        (ih (b :: output) b true)
      have ht : 6 + (6 * bits.length + 4) = 6 * (b :: bits).length + 4 := by
        simp only [List.length_cons]
        omega
      simpa only [ht, Encoding.frame_cons, List.cons_append, List.reverse_cons,
        List.append_assoc, List.singleton_append, List.nil_append] using h

/-! ## In-place removal of one escape frame -/

/-! The compiler turns the preceding actual instruction traces into actual
primitive tape executions. Each overhead below belongs to one fixed program. -/

end SubexponentialSAT.ParserProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecClauseCost
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.embedCfg_id _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.embedCfg_register _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.embedCfg_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.link_initial _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.link_terminal _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.compiled_exit _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.compiled_site _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.addService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.doneExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.errorExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.mulService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushService_halt _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code0 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code1 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code2 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code3 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code4 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Explicit costs for the executable clause loops

These routines return their result together with the number of charged events
in the displayed recursive execution. A recursive list-case inspection costs
one event; a literal equality test costs one further event. These are list-loop
and comparison units, **not** primitive bit-machine transitions. In particular,
`DecidableEq α` is an equality interface, not a unit-cost bit implementation.
No cost is attached to an arbitrary uninstrumented function.
-/

namespace SubexponentialSAT.ExecClauseCost

universe u v
variable {α : Type u} {β : Type v}

open SubexponentialSAT.BitProgram

theorem bitEquality_nil_nil (r : Fin 5 → Bool) :
    Trace bitEqualityProgram 7 (bitEqualityStart r [] [])
      (bitEqualityEnd (poppedRegs r none none) [] [] true) := by
  apply SubexponentialSAT.Computation.Trace.of_iterate
  simp [Function.iterate_succ_apply, step, bitEqualityProgram, execInstr,
    bitEqualityStart, bitEqualityEnd, poppedRegs, readRegs, bitStacks]
  funext i
  fin_cases i <;> simp [bitStacks]

theorem bitEquality_cons_nil (r : Fin 5 → Bool) (x : Bool) (xs : List Bool) :
    Trace bitEqualityProgram 6 (bitEqualityStart r (x :: xs) [])
      (bitEqualityEnd (poppedRegs r (some x) none) xs [] false) := by
  apply SubexponentialSAT.Computation.Trace.of_iterate
  simp [Function.iterate_succ_apply, step, bitEqualityProgram, execInstr,
    bitEqualityStart, bitEqualityEnd, poppedRegs, readRegs, bitStacks]
  funext i
  fin_cases i <;> simp [bitStacks]

theorem bitEquality_nil_cons (r : Fin 5 → Bool) (y : Bool) (ys : List Bool) :
    Trace bitEqualityProgram 6 (bitEqualityStart r [] (y :: ys))
      (bitEqualityEnd (poppedRegs r none (some y)) [] ys false) := by
  apply SubexponentialSAT.Computation.Trace.of_iterate
  simp [Function.iterate_succ_apply, step, bitEqualityProgram, execInstr,
    bitEqualityStart, bitEqualityEnd, poppedRegs, readRegs, bitStacks]
  funext i
  fin_cases i <;> simp [bitStacks]

theorem bitEquality_cons_eq (r : Fin 5 → Bool) (x : Bool) (xs ys : List Bool) :
    Trace bitEqualityProgram 7 (bitEqualityStart r (x :: xs) (x :: ys))
      (bitEqualityStart (Function.update (poppedRegs r (some x) (some x)) 4 false) xs ys) := by
  apply SubexponentialSAT.Computation.Trace.of_iterate
  simp [Function.iterate_succ_apply, step, bitEqualityProgram, execInstr,
    bitEqualityStart, poppedRegs, readRegs, bitStacks]
  funext i
  fin_cases i <;> simp [bitStacks]

theorem bitEquality_cons_ne (r : Fin 5 → Bool) (x y : Bool) (xs ys : List Bool)
    (h : x ≠ y) :
    Trace bitEqualityProgram 9 (bitEqualityStart r (x :: xs) (y :: ys))
      (bitEqualityEnd (poppedRegs r (some x) (some y)) xs ys false) := by
  have hxor : (x ^^ y) = true := by cases x <;> cases y <;> simp_all
  apply SubexponentialSAT.Computation.Trace.of_iterate
  simp [Function.iterate_succ_apply, step, bitEqualityProgram, execInstr,
    bitEqualityStart, bitEqualityEnd, poppedRegs, readRegs, bitStacks, hxor]
  funext i
  fin_cases i <;> simp [bitStacks]


/-- A genuine instruction trace. Comparison destroys the inspected prefixes;
it may leave residual tails on an early mismatch. -/
theorem bitEquality_runs (r : Fin 5 → Bool) (xs ys : List Bool) :
    ∃ n ≤ 9 * (xs.length + 1), ∃ c : Cfg 5 2 10,
      Trace bitEqualityProgram n (bitEqualityStart r xs ys) c ∧
      c.pc = none ∧ c.regs 4 = decide (xs = ys) := by
  induction xs generalizing r ys with
  | nil =>
    cases ys with
    | nil =>
      refine ⟨7, by simp, bitEqualityEnd (poppedRegs r none none) [] [] true,
        bitEquality_nil_nil r, rfl, ?_⟩
      simp [bitEqualityEnd]
    | cons y ys =>
      refine ⟨6, by simp, bitEqualityEnd (poppedRegs r none (some y)) [] ys false,
        bitEquality_nil_cons r y ys, rfl, ?_⟩
      simp [bitEqualityEnd]
  | cons x xs ih =>
    cases ys with
    | nil =>
      refine ⟨6, by simp; omega,
        bitEqualityEnd (poppedRegs r (some x) none) xs [] false,
        bitEquality_cons_nil r x xs, rfl, ?_⟩
      simp [bitEqualityEnd]
    | cons y ys =>
      by_cases hxy : x = y
      · subst y
        obtain ⟨n, hn, c, hc, hpc, hout⟩ :=
          ih (Function.update (poppedRegs r (some x) (some x)) 4 false) ys
        refine ⟨7 + n, ?_, c, (bitEquality_cons_eq r x xs ys).trans hc, hpc, ?_⟩
        · simp only [List.length_cons]
          omega
        · simpa using hout
      · refine ⟨9, by simp,
          bitEqualityEnd (poppedRegs r (some x) (some y)) xs ys false,
          bitEquality_cons_ne r x y xs ys hxy, rfl, ?_⟩
        simp [bitEqualityEnd, hxy]

theorem bitEquality_runsIn (r : Fin 5 → Bool) (xs ys : List Bool) :
    ∃ c : Cfg 5 2 10,
      RunsIn bitEqualityProgram (9 * (xs.length + 1)) (bitEqualityStart r xs ys) c ∧
      c.pc = none ∧ c.regs 4 = decide (xs = ys) := by
  obtain ⟨n, hn, c, hc, hpc, hout⟩ := bitEquality_runs r xs ys
  exact ⟨c, ⟨n, hn, hc⟩, hpc, hout⟩


theorem bitEquality_step_length_le {c c' : Cfg 5 2 10}
    (h : step bitEqualityProgram c = some c') (i : Fin 2) :
    (c'.stacks i).length ≤ (c.stacks i).length := by
  cases hpc : c.pc with
  | none => simp [step, hpc] at h
  | some q =>
    have he : execInstr (bitEqualityProgram.code q) c = c' := by
      simpa [step, hpc] using h
    subst c'
    fin_cases q <;> simp [ execInstr]
    all_goals
      simp only [Function.update_apply]
      split <;> simp_all [List.length_tail]

theorem bitEquality_trace_length_le {c c' : Cfg 5 2 10} {n : ℕ}
    (h : Trace bitEqualityProgram n c c') (i : Fin 2) :
    (c'.stacks i).length ≤ (c.stacks i).length := by
  induction h with
  | refl => exact le_rfl
  | cons hs ht ih => exact ih.trans (bitEquality_step_length_le hs i)

/-- The additional size postcondition permits the caller to charge cleanup. -/
theorem bitEquality_runsIn_bounded (r : Fin 5 → Bool) (xs ys : List Bool) :
    ∃ c : Cfg 5 2 10,
      RunsIn bitEqualityProgram (9 * (xs.length + 1)) (bitEqualityStart r xs ys) c ∧
      c.pc = none ∧ c.regs 4 = decide (xs = ys) ∧
      (c.stacks 0).length ≤ xs.length ∧ (c.stacks 1).length ≤ ys.length := by
  obtain ⟨c, ⟨n, hn, ht⟩, hpc, hout⟩ := bitEquality_runsIn r xs ys
  refine ⟨c, ⟨n, hn, ht⟩, hpc, hout, ?_, ?_⟩
  · simpa [bitEqualityStart, bitStacks] using bitEquality_trace_length_le ht 0
  · simpa [bitEqualityStart, bitStacks] using bitEquality_trace_length_le ht 1


end SubexponentialSAT.ExecClauseCost

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_StructuredProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_stack_self _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_one _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_three _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_two _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_zero _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_equivalent _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_reverse _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_stacks _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_strict _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.embedCfg_id _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.embedCfg_register _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.embedCfg_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.link_initial _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.link_terminal _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_found _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_payload _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_present _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_source _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_tag _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.compiled_exit _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.compiled_site _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.addService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.doneExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.errorExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.mulService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushService_halt _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code0 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code1 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code2 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code3 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code4 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Structured programs compiled to finite bit instruction tables

The syntax has no unbounded natural-number registers or semantic-function
instructions. All data operations are the concrete Boolean-register and stack
instructions of BitProgram. Loops inspect a Boolean register, and changing data
never changes the finite generated instruction table.
-/

namespace SubexponentialSAT.StructuredProgram

open SubexponentialSAT.BitProgram

namespace Atom

theorem exec_instr {r s l : ℕ} (a : Atom r s) (d : State r s)
    (pc : Option (Fin l)) (next : Fin l) :
    execInstr (a.instr next) (d.withPC pc) = (a.eval d).withPC (some next) := by
  cases a <;> rfl

end Atom

/-- The compiler correctness statement is about the actual BitProgram step.
The local table-agreement premise is discharged by the whole-program compiler. -/
theorem eval_trace {r s : ℕ} {c : Cmd r s} {n : ℕ} {a b : State r s}
    (h : Eval c n a b) :
    ∀ {l : ℕ} (p : Program r s l) (embed : Site c → Fin l) (exit : Fin l),
    (∀ q, p.code (embed q) = code c embed exit q) →
    Trace p n (a.withPC (some (entry c embed exit))) (b.withPC (some exit)) := by
  induction h with
  | skip d =>
      intro l p embed exit hcode
      exact .refl _
  | atom op d =>
      intro l p embed exit hcode
      refine .cons ?_ (.refl _)
      rw [← Atom.exec_instr op d (some (entry (.atom op) embed exit)) exit]
      exact step_code p _ (embed ()) (op.instr exit) rfl (hcode ())
  | @seq first second n m a b c hf hs ihf ihs =>
      intro l p embed exit hcode
      exact (ihf p (embed ∘ Sum.inl) (entry second (embed ∘ Sum.inr) exit)
        (fun q => hcode (.inl q))).trans
        (ihs p (embed ∘ Sum.inr) exit (fun q => hcode (.inr q)))
  | @ite_true test yes no n a b ht he ih =>
      intro l p embed exit hcode
      apply SubexponentialSAT.Computation.Trace.cons _
        (ih p (fun q => embed (some (.inl q))) exit (fun q => hcode (some (.inl q))))
      simp [step, State.withPC, entry, hcode none, code, execInstr, ht]
  | @ite_false test yes no n a b ht he ih =>
      intro l p embed exit hcode
      apply SubexponentialSAT.Computation.Trace.cons _
        (ih p (fun q => embed (some (.inr q))) exit (fun q => hcode (some (.inr q))))
      simp [step, State.withPC, entry, hcode none, code, execInstr, ht]
  | @while_false test body a ht =>
      intro l p embed exit hcode
      refine .cons ?_ (.refl _)
      simp [step, State.withPC, entry, hcode none, code, execInstr, ht]
  | @while_true test body n m a b c ht hb hw ihb ihw =>
      intro l p embed exit hcode
      apply SubexponentialSAT.Computation.Trace.cons _
        ((ihb p (embed ∘ some) (embed none) (fun q => hcode (some q))).trans
          (ihw p embed exit hcode))
      simp [step, State.withPC, entry, hcode none, code, execInstr, ht]

end SubexponentialSAT.StructuredProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_StructuredCalls
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.size_forCmd _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_stack_self _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_one _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_three _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_two _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_zero _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_equivalent _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_reverse _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_stacks _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_strict _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_found _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_payload _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_present _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_source _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_state _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_tag _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.addService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.doneExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.errorExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.mulService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushService_halt _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code0 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code1 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code2 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code3 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code4 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Structured invocation of existing finite bit programs

A call contains a fixed finite instruction table. Its execution premise is an
actual trace of that table, rather than a semantic or cost oracle. Compilation
relocates all its instructions and replaces each halt by a return jump. Thus
arbitrary cyclic subroutines can occur inside structured loops without manually
assigning global labels.
-/

namespace SubexponentialSAT.StructuredCalls

open SubexponentialSAT.BitProgram

/-- Exact execution preservation, proved with the concrete subroutine linker
in the call case. -/
theorem eval_trace {r s : ℕ} {c : Cmd r s} {n : ℕ} {a b : State r s}
    (h : Eval c n a b) :
    ∀ {l : ℕ} (p : Program r s l) (embed : Site c → Fin l) (exit : Fin l),
    (∀ q, p.code (embed q) = code c embed exit q) →
    Trace p n (a.withPC (some (entry c embed exit))) (b.withPC (some exit)) := by
  induction h with
  | base he =>
      intro l p embed exit hcode
      exact StructuredProgram.eval_trace he p embed exit hcode
  | @call labels routine n a b ht =>
      intro l p embed exit hcode
      have hrun := ProgramLinking.relocate_trace routine p id id embed (some exit)
        (a.withPC (some (embed routine.entry))) Function.injective_id Function.injective_id
        hcode ht
      simpa [ProgramLinking.embedCfg, ProgramLinking.relocatePc,
        StructuredProgram.State.withPC, entry] using hrun
  | @seq first second n m a b c hf hs ihf ihs =>
      intro l p embed exit hcode
      exact (ihf p (embed ∘ Sum.inl) (entry second (embed ∘ Sum.inr) exit)
        (fun q => hcode (.inl q))).trans
        (ihs p (embed ∘ Sum.inr) exit (fun q => hcode (.inr q)))
  | @ite_true test yes no n a b ht he ih =>
      intro l p embed exit hcode
      apply SubexponentialSAT.Computation.Trace.cons _
        (ih p (fun q => embed (some (.inl q))) exit (fun q => hcode (some (.inl q))))
      simp [step, StructuredProgram.State.withPC, entry, hcode none, code, execInstr, ht]
  | @ite_false test yes no n a b ht he ih =>
      intro l p embed exit hcode
      apply SubexponentialSAT.Computation.Trace.cons _
        (ih p (fun q => embed (some (.inr q))) exit (fun q => hcode (some (.inr q))))
      simp [step, StructuredProgram.State.withPC, entry, hcode none, code, execInstr, ht]
  | @while_false test body a ht =>
      intro l p embed exit hcode
      refine .cons ?_ (.refl _)
      simp [step, StructuredProgram.State.withPC, entry, hcode none, code, execInstr, ht]
  | @while_true test body n m a b c ht hb hw ihb ihw =>
      intro l p embed exit hcode
      apply SubexponentialSAT.Computation.Trace.cons _
        ((ihb p (embed ∘ some) (embed none) (fun q => hcode (some q))).trans
          (ihw p embed exit hcode))
      simp [step, StructuredProgram.State.withPC, entry, hcode none, code, execInstr, ht]

theorem compiled_trace {r s : ℕ} {c : Cmd r s} {n : ℕ} {a b : State r s}
    (h : Eval c n a b) (inputStack outputStack : Fin s) :
    Trace (compiled c inputStack outputStack) n
      (a.withPC (some (compiled c inputStack outputStack).entry))
      (b.withPC (some (exitAddress c))) :=
  eval_trace h _ _ _ (compiled_site c inputStack outputStack)

theorem compiled_halt_trace {r s : ℕ} {c : Cmd r s} {n : ℕ} {a b : State r s}
    (h : Eval c n a b) (inputStack outputStack : Fin s) :
    Trace (compiled c inputStack outputStack) (n + 1)
      (a.withPC (some (compiled c inputStack outputStack).entry)) (b.withPC none) := by
  apply (compiled_trace h inputStack outputStack).trans
  refine .cons ?_ (.refl _)
  rw [step]
  simp only [StructuredProgram.State.withPC, Option.map_some]
  rw [compiled_exit]
  rfl

theorem embedState_register {r s R S : ℕ}
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (frame : State R S) (d : State r s)
    (hinj : Function.Injective register) (i : Fin r) :
    (embedState register stack frame d).regs (register i) = d.regs i :=
  hinj.extend_apply _ _ _

theorem embedState_stack {r s R S : ℕ}
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (frame : State R S) (d : State r s)
    (hinj : Function.Injective stack) (i : Fin s) :
    (embedState register stack frame d).stacks (stack i) = d.stacks i :=
  hinj.extend_apply _ _ _

theorem embedState_register_frame {r s R S : ℕ}
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (frame : State R S) (d : State r s) (i : Fin R)
    (hi : ¬ ∃ j, register j = i) :
    (embedState register stack frame d).regs i = frame.regs i :=
  Function.extend_apply' _ _ _ hi

theorem embedState_stack_frame {r s R S : ℕ}
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (frame : State R S) (d : State r s) (i : Fin S)
    (hi : ¬ ∃ j, stack j = i) :
    (embedState register stack frame d).stacks i = frame.stacks i :=
  Function.extend_apply' _ _ _ hi

/-- Invoke an existing smaller program using fixed injective port assignments.
Its exact trace count is retained, and all unassigned caller data is framed. -/
theorem eval_call_lifted {r s l R S : ℕ} (p : Program r s l)
    (register : Fin r → Fin R) (stack : Fin s → Fin S) (frame : State R S)
    (hregister : Function.Injective register) (hstack : Function.Injective stack)
    {n : ℕ} {a b : State r s}
    (h : Trace p n (a.withPC (some p.entry)) (b.withPC none)) :
    Eval (.call (ProgramLinking.liftProgram p register stack)) n
      (embedState register stack frame a) (embedState register stack frame b) := by
  apply Eval.call
  simpa [ProgramLinking.embedCfg, ProgramLinking.relocatePc, embedState,
    StructuredProgram.State.withPC, ProgramLinking.liftProgram] using
    ProgramLinking.liftProgram_trace p register stack (frame.withPC none) hregister hstack h

end SubexponentialSAT.StructuredCalls

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecClauseCost39Lift
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.size_forCmd _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_stack_self _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_one _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_three _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_two _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_zero _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_equivalent _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_reverse _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_stacks _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_strict _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_found _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_payload _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_present _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_source _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_state _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_tag _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.addService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.doneExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.errorExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.mulService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushService_halt _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code0 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code1 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code2 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code3 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code4 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms
namespace SubexponentialSAT.ExecClauseCost
open SubexponentialSAT.BitProgram SubexponentialSAT.StructuredCalls

theorem membershipEqReg_injective : Function.Injective membershipEqReg := by
  intro i j h
  apply Fin.ext
  exact congrArg (fun x : Fin 7 => x.val) h

theorem membershipEqStack_injective : Function.Injective membershipEqStack := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [membershipEqStack]

private theorem embed_restricted {r s R S : ℕ}
    (reg : Fin r → Fin R) (stk : Fin s → Fin S)
    (hr : Function.Injective reg) (hs : Function.Injective stk)
    (frame : State R S) :
    embedState reg stk frame ⟨frame.regs ∘ reg, frame.stacks ∘ stk⟩ = frame := by
  cases frame with
  | mk regs stkValues =>
    unfold embedState
    congr 1
    · funext i
      by_cases h : ∃ j, reg j = i
      · obtain ⟨j, rfl⟩ := h
        exact hr.extend_apply _ _ _
      · exact Function.extend_apply' _ _ _ h
    · funext i
      by_cases h : ∃ j, stk j = i
      · obtain ⟨j, rfl⟩ := h
        exact hs.extend_apply _ _ _
      · exact Function.extend_apply' _ _ _ h

/-- The actual comparator call framed in the membership routine's fixed ports.
Unassigned data is preserved, and the inspected stacks retain bounded tails. -/
theorem membershipEq_eval (d : State 7 5) :
    ∃ n ≤ 9 * ((d.stacks 1).length + 1), ∃ e : State 7 5,
      Eval (.call membershipEqProgram) n d e ∧
      e.regs 4 = decide (d.stacks 1 = d.stacks 3) ∧
      e.stacks 0 = d.stacks 0 ∧ e.stacks 2 = d.stacks 2 ∧ e.stacks 4 = d.stacks 4 ∧
      (e.stacks 1).length ≤ (d.stacks 1).length ∧
      (e.stacks 3).length ≤ (d.stacks 3).length ∧
      e.regs 5 = d.regs 5 ∧ e.regs 6 = d.regs 6 := by
  let a : State 5 2 := ⟨d.regs ∘ membershipEqReg, d.stacks ∘ membershipEqStack⟩
  obtain ⟨c, ⟨n, hn, ht⟩, hpc, hout, hleft, hright⟩ :=
    bitEquality_runsIn_bounded (d.regs ∘ membershipEqReg) (d.stacks 1) (d.stacks 3)
  have ha : a.withPC (some bitEqualityProgram.entry) =
      bitEqualityStart (d.regs ∘ membershipEqReg) (d.stacks 1) (d.stacks 3) := by
    unfold a SubexponentialSAT.StructuredProgram.State.withPC bitEqualityStart bitEqualityProgram
    congr 1
    funext i
    fin_cases i <;> rfl
  have hc : (SubexponentialSAT.StructuredProgram.State.ofCfg c).withPC (none : Option (Fin 10)) = c := by
    cases c
    simp_all [SubexponentialSAT.StructuredProgram.State.ofCfg, SubexponentialSAT.StructuredProgram.State.withPC]
  have htrace : Trace bitEqualityProgram n (a.withPC (some bitEqualityProgram.entry))
      ((SubexponentialSAT.StructuredProgram.State.ofCfg c).withPC none) := by
    rw [ha, hc]
    exact ht
  have heval := eval_call_lifted bitEqualityProgram membershipEqReg membershipEqStack d
    membershipEqReg_injective membershipEqStack_injective htrace
  have hstart : embedState membershipEqReg membershipEqStack d a = d :=
    embed_restricted _ _ membershipEqReg_injective membershipEqStack_injective d
  rw [hstart] at heval
  let e := embedState membershipEqReg membershipEqStack d (SubexponentialSAT.StructuredProgram.State.ofCfg c)
  refine ⟨n, hn, e, heval, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change e.regs (membershipEqReg 4) = _
    rw [embedState_register _ _ _ _ membershipEqReg_injective]
    exact hout
  · exact embedState_stack_frame _ _ _ _ _ (by decide)
  · exact embedState_stack_frame _ _ _ _ _ (by decide)
  · exact embedState_stack_frame _ _ _ _ _ (by decide)
  · change (e.stacks (membershipEqStack 0)).length ≤ _
    rw [embedState_stack _ _ _ _ membershipEqStack_injective]
    exact hleft
  · change (e.stacks (membershipEqStack 1)).length ≤ _
    rw [embedState_stack _ _ _ _ membershipEqStack_injective]
    exact hright
  · exact embedState_register_frame _ _ _ _ _ (by decide)
  · exact embedState_register_frame _ _ _ _ _ (by decide)

end SubexponentialSAT.ExecClauseCost

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_RecordPrograms
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.size_forCmd _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_stack_self _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_one _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_three _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_two _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_zero _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_equivalent _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_reverse _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_stacks _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_strict _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.Filter.unread_false _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.SubexpNormalizeProgram.unread_false _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.addService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.doneExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.errorExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.mulService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushService_halt _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code0 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code1 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code2 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code3 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code4 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-! A reusable actual iterator over the project's framed-record representation.
The callback is a fixed structured program, whose executions are measured in the
same semantics as the parser and iterator. It is never an atomic semantic oracle.
-/

namespace SubexponentialSAT.RecordPrograms

open SubexponentialSAT.BitProgram SubexponentialSAT.StructuredCalls

theorem state_stack_frame {r s : ℕ} (p : Ports r s) (base : State r s)
    (v pr f : Bool) (src out : List Bool) (i : Fin s)
    (hs : i ≠ p.source) (hp : i ≠ p.payload) :
    (state p base v pr f src out).stacks i = base.stacks i := by
  simp [state, hs, hp]

theorem state_eq_self {r s : ℕ} (p : Ports r s) (base : State r s)
    (v pr f : Bool) (src out : List Bool)
    (ht : base.regs p.tag = v) (hp : base.regs p.present = pr)
    (hf : base.regs p.found = f) (hs : base.stacks p.source = src)
    (ho : base.stacks p.payload = out) : state p base v pr f src out = base := by
  cases base with
  | mk regs stk =>
      simp only at ht hp hf hs ho
      simp only [state]
      congr 1
      · funext i
        by_cases hit : i = p.tag <;> by_cases hip : i = p.present <;>
          by_cases hif : i = p.found <;> subst_vars <;>
          simp_all []
      · funext i
        by_cases his : i = p.source <;> by_cases hio : i = p.payload <;>
          subst_vars <;> simp_all []

theorem registerMap_injective {r s : ℕ} (p : Ports r s) : Function.Injective (registerMap p) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [registerMap, p.tag_ne_present, Ne.symm p.tag_ne_present]

theorem stackMap_injective {r s : ℕ} (p : Ports r s) : Function.Injective (stackMap p) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [stackMap, p.source_ne_payload, Ne.symm p.source_ne_payload]

private theorem extend_pair {α β : Type} [DecidableEq α] (x y : α) (hxy : x ≠ y)
    (a b : β) (base : α → β) :
    Function.extend (ParserProgram.pair x y) (ParserProgram.pair a b) base =
      Function.update (Function.update base x a) y b := by
  classical
  have hinj : Function.Injective (ParserProgram.pair x y) := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp_all [ParserProgram.pair, Ne.symm hxy]
  funext z
  by_cases hx : z = x
  · subst z
    have h := hinj.extend_apply (ParserProgram.pair a b) base (0 : Fin 2)
    simpa [ParserProgram.pair, hxy] using h
  · by_cases hy : z = y
    · subst z
      have h := hinj.extend_apply (ParserProgram.pair a b) base (1 : Fin 2)
      simpa [ParserProgram.pair] using h
    · have hout : ¬ ∃ i, ParserProgram.pair x y i = z := by
        rintro ⟨i, hi⟩
        fin_cases i <;> simp [ParserProgram.pair] at hi <;> subst z <;> contradiction
      rw [Function.extend_apply' _ _ _ hout]
      simp [hx, hy]

theorem embed_parserState {r s : ℕ} (p : Ports r s) (base : State r s)
    (v pr f v' pr' : Bool) (src out src' out' : List Bool) :
    embedState (registerMap p) (stackMap p) (state p base v pr f src out)
      (parserState v' pr' src' out') = state p base v' pr' f src' out' := by
  unfold embedState parserState
  change StructuredProgram.State.mk
    (Function.extend (ParserProgram.pair p.tag p.present) (ParserProgram.pair v' pr') _)
    (Function.extend (ParserProgram.pair p.source p.payload) (ParserProgram.pair src' out') _) = _
  rw [extend_pair _ _ p.tag_ne_present, extend_pair _ _ p.source_ne_payload]
  apply congrArg₂ StructuredProgram.State.mk
  · funext i
    by_cases ht : i = p.tag <;> by_cases hp : i = p.present <;> by_cases hf : i = p.found <;>
      simp_all [state, Function.update_apply, p.found_ne_tag, p.found_ne_present,
        p.tag_ne_present]
  · funext i
    by_cases hs : i = p.source <;> by_cases hp : i = p.payload <;>
      simp_all [state, Function.update_apply]

/-- The callback receives the reversed payload, with every auxiliary port framed. -/
theorem reader_eval {r s : ℕ} (p : Ports r s) (base : State r s)
    (bits tail out : List Bool) (v pr f : Bool) :
    Eval (reader p) (6 * bits.length + 4)
      (state p base v pr f (Encoding.frame bits ++ tail) out)
      (state p base false true f tail (bits.reverse ++ out)) := by
  have h := eval_call_lifted ParserProgram.frameProgram (registerMap p) (stackMap p)
    (state p base v pr f (Encoding.frame bits ++ tail) out)
    (registerMap_injective p) (stackMap_injective p)
    (a := parserState v pr (Encoding.frame bits ++ tail) out)
    (b := parserState false true tail (bits.reverse ++ out))
    (ParserProgram.frame_trace bits tail out v pr)
  simpa only [embed_parserState, reader] using h

theorem set_found_eval {r s : ℕ} (p : Ports r s) (base : State r s)
    (v pr f f' : Bool) (src out : List Bool) :
    Eval (atom (.set p.found f')) 1 (state p base v pr f src out)
      (state p base v pr f' src out) := by
  have h : (StructuredProgram.Atom.set p.found f').eval (state p base v pr f src out) =
      state p base v pr f' src out := by
    simp [StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg, execInstr, state]
  rw [← h]
  exact .base (.atom _ _)

theorem set_tag_eval {r s : ℕ} (p : Ports r s) (base : State r s)
    (v pr f v' : Bool) (src out : List Bool) :
    Eval (atom (.set p.tag v')) 1 (state p base v pr f src out)
      (state p base v' pr f src out) := by
  have h : (StructuredProgram.Atom.set p.tag v').eval (state p base v pr f src out) =
      state p base v' pr f src out := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i
      by_cases ht : i = p.tag <;> by_cases hp : i = p.present <;> by_cases hf : i = p.found <;>
        simp_all [ StructuredProgram.Atom.instr, execInstr,
          state, p.found_ne_tag, p.tag_ne_present,
          Ne.symm p.tag_ne_present]
    · rfl
  rw [← h]
  exact .base (.atom _ _)

theorem pop_eval {r s : ℕ} (p : Ports r s) (base : State r s)
    (v pr f b : Bool) (src out : List Bool) :
    Eval (atom (.pop p.source p.tag p.present)) 1 (state p base v pr f (b :: src) out)
      (state p base b true f src out) := by
  have h : (StructuredProgram.Atom.pop p.source p.tag p.present).eval
      (state p base v pr f (b :: src) out) = state p base b true f src out := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i
      by_cases ht : i = p.tag <;> by_cases hp : i = p.present <;> by_cases hf : i = p.found <;>
        simp_all [ StructuredProgram.Atom.instr, execInstr,
          readRegs, state, p.found_ne_tag, p.found_ne_present,
          p.tag_ne_present, p.source_ne_payload]
    · funext i
      by_cases hs : i = p.source <;> by_cases hp : i = p.payload <;>
        simp_all [ StructuredProgram.Atom.instr, execInstr,
          state, p.source_ne_payload, Ne.symm p.source_ne_payload]
  rw [← h]
  exact .base (.atom _ _)

theorem pop_list_eval {r s : ℕ} (p : Ports r s) (base : State r s)
    (records : List (List Bool)) (suffix : List Bool) (v pr : Bool) :
    Eval (atom (.pop p.source p.tag p.present)) 1
      (state p base v pr false (Encoding.encodeList id records ++ suffix) [])
      (afterTag p base records suffix) := by
  cases records with
  | nil => simpa [Encoding.encodeList, afterTag] using pop_eval p base v pr false false suffix []
  | cons bits rest =>
      simpa [Encoding.encodeList, afterTag, List.append_assoc] using
        pop_eval p base v pr false true
          (Encoding.frame bits ++ (Encoding.encodeList id rest ++ suffix)) []

/-- Measured loop execution, including the final failed loop guard. -/
theorem loop_run {r s : ℕ} (p : Ports r s) (callback : Cmd r s)
    (test : List Bool → Bool) (cost : List Bool → ℕ) (invariant : State r s → Prop)
    (contract : CallbackContract p callback test cost invariant)
    (records : List (List Bool)) (suffix : List Bool) (base : State r s)
    (valid : invariant base) :
    ∃ (n : ℕ) (next : State r s), n ≤ 1 + budget cost records ∧ invariant next ∧
      Eval (loop p callback) n (afterTag p base records suffix)
        (state p next false true (records.any test) (unread test records suffix) []) := by
  induction records generalizing base with
  | nil =>
      refine ⟨1, base, by simp [budget], valid, ?_⟩
      apply Eval.while_false
      simp [afterTag]
  | cons bits rest ih =>
      let tail := Encoding.encodeList id rest ++ suffix
      obtain ⟨n, middle, hn, hmiddle, hcallback⟩ := contract bits tail base valid
      have hreader : Eval (reader p) (6 * bits.length + 4)
          (afterTag p base (bits :: rest) suffix)
          (state p base false true false tail bits.reverse) := by
        simpa [afterTag, tail] using reader_eval p base bits tail [] true true false
      have hguard : (afterTag p base (bits :: rest) suffix).regs p.tag = true := by
        simp [afterTag]
      cases ht : test bits with
      | true =>
          have hbranch : Eval
              (.ite p.found (atom (.set p.tag false)) (atom (.pop p.source p.tag p.present))) 2
              (state p middle false true (test bits) tail [])
              (state p middle false true true tail []) := by
            rw [ht]
            apply Eval.ite_true (by simp)
            exact set_tag_eval p middle false true true false tail []
          have hbody := Eval.seq hreader (Eval.seq hcallback hbranch)
          have hfinish : Eval (loop p callback) 1
              (state p middle false true true tail [])
              (state p middle false true true tail []) :=
            Eval.while_false (by simp)
          have hrun := Eval.while_true hguard hbody hfinish
          refine ⟨(6 * bits.length + 4 + (n + 2)) + 1 + 1, middle, ?_, hmiddle, ?_⟩
          · simp only [budget]
            omega
          · simpa [loop, body, unread, ht, tail] using hrun
      | false =>
          have hbranch : Eval
              (.ite p.found (atom (.set p.tag false)) (atom (.pop p.source p.tag p.present))) 2
              (state p middle false true (test bits) tail [])
              (afterTag p middle rest suffix) := by
            rw [ht]
            apply Eval.ite_false (by simp)
            exact pop_list_eval p middle rest suffix false true
          have hbody := Eval.seq hreader (Eval.seq hcallback hbranch)
          obtain ⟨m, next, hm, hnext, hrest⟩ := ih middle hmiddle
          have hrun := Eval.while_true hguard hbody hrest
          refine ⟨(6 * bits.length + 4 + (n + 2)) + m + 1, next, ?_, hnext, ?_⟩
          · simp only [budget]
            omega
          · simpa [loop, body, unread, ht] using hrun

/-- One fixed iterator handles all record counts and payload lengths. The
bound sums genuine callback executions and parser/guard instructions. -/
theorem iterate_run {r s : ℕ} (p : Ports r s) (callback : Cmd r s)
    (test : List Bool → Bool) (cost : List Bool → ℕ) (invariant : State r s → Prop)
    (contract : CallbackContract p callback test cost invariant)
    (records : List (List Bool)) (suffix : List Bool) (base : State r s)
    (valid : invariant base) (v pr f : Bool) :
    ∃ (n : ℕ) (next : State r s), n ≤ 3 + budget cost records ∧ invariant next ∧
      Eval (iterate p callback) n
        (state p base v pr f (Encoding.encodeList id records ++ suffix) [])
        (state p next false true (records.any test) (unread test records suffix) []) := by
  obtain ⟨n, next, hn, hnext, hloop⟩ := loop_run p callback test cost invariant contract
    records suffix base valid
  refine ⟨1 + (1 + n), next, by omega, hnext, ?_⟩
  exact Eval.seq (set_found_eval p base v pr f false _ [])
    (Eval.seq (pop_list_eval p base records suffix v pr) hloop)

theorem loop_run_with {r s : ℕ} (p : Ports r s) (callback : Cmd r s)
    (test : List Bool → Bool) (cost : List Bool → ℕ) (invariant : State r s → Prop)
    (effect : List Bool → State r s → State r s → Prop)
    (contract : CallbackContractWith p callback test cost invariant effect)
    (records : List (List Bool)) (suffix : List Bool) (base : State r s)
    (valid : invariant base) :
    ∃ (n : ℕ) (next : State r s), n ≤ 1 + budget cost records ∧ invariant next ∧
      Visits test effect records base next ∧
      Eval (loop p callback) n (afterTag p base records suffix)
        (state p next false true (records.any test) (unread test records suffix) []) := by
  induction records generalizing base with
  | nil =>
      refine ⟨1, base, by simp [budget], valid, Visits.nil _, ?_⟩
      apply Eval.while_false
      simp [afterTag]
  | cons bits rest ih =>
      let tail := Encoding.encodeList id rest ++ suffix
      obtain ⟨n, middle, hn, hmiddle, heffect, hcallback⟩ := contract bits tail base valid
      have hreader : Eval (reader p) (6 * bits.length + 4)
          (afterTag p base (bits :: rest) suffix)
          (state p base false true false tail bits.reverse) := by
        simpa [afterTag, tail] using reader_eval p base bits tail [] true true false
      have hguard : (afterTag p base (bits :: rest) suffix).regs p.tag = true := by
        simp [afterTag]
      cases ht : test bits with
      | true =>
          have hbranch : Eval
              (.ite p.found (atom (.set p.tag false)) (atom (.pop p.source p.tag p.present))) 2
              (state p middle false true (test bits) tail [])
              (state p middle false true true tail []) := by
            rw [ht]
            apply Eval.ite_true (by simp)
            exact set_tag_eval p middle false true true false tail []
          have hbody := Eval.seq hreader (Eval.seq hcallback hbranch)
          have hfinish : Eval (loop p callback) 1
              (state p middle false true true tail [])
              (state p middle false true true tail []) := Eval.while_false (by simp)
          have hrun := Eval.while_true hguard hbody hfinish
          refine ⟨(6 * bits.length + 4 + (n + 2)) + 1 + 1, middle, ?_, hmiddle,
            Visits.hit ht heffect, ?_⟩
          · simp only [budget]
            omega
          · simpa [loop, body, unread, ht, tail] using hrun
      | false =>
          have hbranch : Eval
              (.ite p.found (atom (.set p.tag false)) (atom (.pop p.source p.tag p.present))) 2
              (state p middle false true (test bits) tail [])
              (afterTag p middle rest suffix) := by
            rw [ht]
            apply Eval.ite_false (by simp)
            exact pop_list_eval p middle rest suffix false true
          have hbody := Eval.seq hreader (Eval.seq hcallback hbranch)
          obtain ⟨m, next, hm, hnext, hhistory, hrest⟩ := ih middle hmiddle
          have hrun := Eval.while_true hguard hbody hrest
          refine ⟨(6 * bits.length + 4 + (n + 2)) + m + 1, next, ?_, hnext,
            Visits.miss ht heffect hhistory, ?_⟩
          · simp only [budget]
            omega
          · simpa [loop, body, unread, ht] using hrun

/-- The effect-sensitive form is useful for map/filter/fold builders. -/
theorem iterate_run_with {r s : ℕ} (p : Ports r s) (callback : Cmd r s)
    (test : List Bool → Bool) (cost : List Bool → ℕ) (invariant : State r s → Prop)
    (effect : List Bool → State r s → State r s → Prop)
    (contract : CallbackContractWith p callback test cost invariant effect)
    (records : List (List Bool)) (suffix : List Bool) (base : State r s)
    (valid : invariant base) (v pr f : Bool) :
    ∃ (n : ℕ) (next : State r s), n ≤ 3 + budget cost records ∧ invariant next ∧
      Visits test effect records base next ∧
      Eval (iterate p callback) n
        (state p base v pr f (Encoding.encodeList id records ++ suffix) [])
        (state p next false true (records.any test) (unread test records suffix) []) := by
  obtain ⟨n, next, hn, hnext, hhistory, hloop⟩ :=
    loop_run_with p callback test cost invariant effect contract records suffix base valid
  refine ⟨1 + (1 + n), next, by omega, hnext, hhistory, ?_⟩
  exact Eval.seq (set_found_eval p base v pr f false _ [])
    (Eval.seq (pop_list_eval p base records suffix v pr) hloop)

theorem budget_le_linear (cost : List Bool → ℕ) (records : List (List Bool))
    (a b : ℕ) (h : ∀ bits ∈ records, cost bits ≤ a * bits.length + b) :
    budget cost records ≤ (a + 6) * (records.map List.length).sum + (b + 7) * records.length := by
  induction records with
  | nil => simp [budget]
  | cons bits rest ih =>
      have hh := h bits (by simp)
      have ht := ih (fun item hi => h item (by simp [hi]))
      simp only [budget, List.map_cons, List.sum_cons, List.length_cons]
      nlinarith

/-- Linear callbacks give a polynomial bound in the actual serialized input,
with all payload bits and record delimiters included. -/
theorem program_budget_le_input (cost : List Bool → ℕ) (records : List (List Bool))
    (a b : ℕ) (h : ∀ bits ∈ records, cost bits ≤ a * bits.length + b) :
    4 + budget cost records ≤
      (a + b + 17) * ((ProgramEncoding.encodeRecords records).length + 1) := by
  have hb := budget_le_linear cost records a b h
  rw [ProgramEncoding.encodeRecords_length]
  let k := a + b + 17
  have hs : (a + 6) * (records.map List.length).sum ≤ k * (records.map List.length).sum :=
    Nat.mul_le_mul_right _ (by dsimp [k]; omega)
  have hr : (b + 7) * records.length ≤ k * records.length :=
    Nat.mul_le_mul_right _ (by dsimp [k]; omega)
  have hfour : 4 ≤ k * 2 := by dsimp [k]; omega
  calc
    4 + budget cost records ≤ k * 2 +
        (k * (records.map List.length).sum + k * records.length) :=
      Nat.add_le_add hfour (hb.trans (Nat.add_le_add hs hr))
    _ = k * ((records.map List.length).sum + records.length + 2) := by ring
    _ ≤ k * (2 * (records.map List.length).sum + 2 * records.length + 1 + 1) :=
      Nat.mul_le_mul_left _ (by omega)

/-- When every callback continues, its auxiliary-state relation folds over
the whole input list in order. This supports exact filter/map output proofs. -/
theorem Visits.fold_of_false {r s : ℕ} {α : Type*}
    {test : List Bool → Bool} {effect : List Bool → State r s → State r s → Prop}
    {records : List (List Bool)} {base next : State r s}
    (h : Visits test effect records base next)
    (never : ∀ bits ∈ records, test bits = false)
    (measure : State r s → α) (update : α → List Bool → α)
    (stepEffect : ∀ bits a b, effect bits a b → measure b = update (measure a) bits) :
    measure next = records.foldl update (measure base) := by
  induction h with
  | nil base => rfl
  | @hit bits rest base next ht he =>
      have hf := never bits (by simp)
      simp [ht] at hf
  | @miss bits rest base middle next ht he hr ih =>
      have hrest : ∀ bits ∈ rest, test bits = false := fun item hi => never item (by simp [hi])
      rw [List.foldl_cons, ← stepEffect bits base middle he]
      exact ih hrest

theorem loop_run_with_on {r s : ℕ} (p : Ports r s) (callback : Cmd r s)
    (test : List Bool → Bool) (cost : List Bool → ℕ) (invariant : State r s → Prop)
    (effect : List Bool → State r s → State r s → Prop) (validPayload : List Bool → Prop)
    (contract : CallbackContractWithOn p callback test cost invariant effect validPayload)
    (records : List (List Bool)) (suffix : List Bool) (base : State r s)
    (validRecords : ∀ bits ∈ records, validPayload bits) (valid : invariant base) :
    ∃ (n : ℕ) (next : State r s), n ≤ 1 + budget cost records ∧ invariant next ∧
      Visits test effect records base next ∧
      Eval (loop p callback) n (afterTag p base records suffix)
        (state p next false true (records.any test) (unread test records suffix) []) := by
  induction records generalizing base with
  | nil =>
      refine ⟨1, base, by simp [budget], valid, Visits.nil _, ?_⟩
      apply Eval.while_false
      simp [afterTag]
  | cons bits rest ih =>
      let tail := Encoding.encodeList id rest ++ suffix
      obtain ⟨n, middle, hn, hmiddle, heffect, hcallback⟩ :=
        contract bits tail base (validRecords bits (by simp)) valid
      have hreader : Eval (reader p) (6 * bits.length + 4)
          (afterTag p base (bits :: rest) suffix)
          (state p base false true false tail bits.reverse) := by
        simpa [afterTag, tail] using reader_eval p base bits tail [] true true false
      have hguard : (afterTag p base (bits :: rest) suffix).regs p.tag = true := by
        simp [afterTag]
      cases ht : test bits with
      | true =>
          have hbranch : Eval
              (.ite p.found (atom (.set p.tag false)) (atom (.pop p.source p.tag p.present))) 2
              (state p middle false true (test bits) tail [])
              (state p middle false true true tail []) := by
            rw [ht]
            apply Eval.ite_true (by simp)
            exact set_tag_eval p middle false true true false tail []
          have hbody := Eval.seq hreader (Eval.seq hcallback hbranch)
          have hfinish : Eval (loop p callback) 1
              (state p middle false true true tail [])
              (state p middle false true true tail []) := Eval.while_false (by simp)
          have hrun := Eval.while_true hguard hbody hfinish
          refine ⟨(6 * bits.length + 4 + (n + 2)) + 1 + 1, middle, ?_, hmiddle,
            Visits.hit ht heffect, ?_⟩
          · simp only [budget]
            omega
          · simpa [loop, body, unread, ht, tail] using hrun
      | false =>
          have hbranch : Eval
              (.ite p.found (atom (.set p.tag false)) (atom (.pop p.source p.tag p.present))) 2
              (state p middle false true (test bits) tail [])
              (afterTag p middle rest suffix) := by
            rw [ht]
            apply Eval.ite_false (by simp)
            exact pop_list_eval p middle rest suffix false true
          have hbody := Eval.seq hreader (Eval.seq hcallback hbranch)
          obtain ⟨m, next, hm, hnext, hhistory, hrest⟩ :=
            ih middle (fun item hi => validRecords item (by simp [hi])) hmiddle
          have hrun := Eval.while_true hguard hbody hrest
          refine ⟨(6 * bits.length + 4 + (n + 2)) + m + 1, next, ?_, hnext,
            Visits.miss ht heffect hhistory, ?_⟩
          · simp only [budget]
            omega
          · simpa [loop, body, unread, ht] using hrun

theorem iterate_run_with_on {r s : ℕ} (p : Ports r s) (callback : Cmd r s)
    (test : List Bool → Bool) (cost : List Bool → ℕ) (invariant : State r s → Prop)
    (effect : List Bool → State r s → State r s → Prop) (validPayload : List Bool → Prop)
    (contract : CallbackContractWithOn p callback test cost invariant effect validPayload)
    (records : List (List Bool)) (suffix : List Bool) (base : State r s)
    (validRecords : ∀ bits ∈ records, validPayload bits) (valid : invariant base)
    (v pr f : Bool) :
    ∃ (n : ℕ) (next : State r s), n ≤ 3 + budget cost records ∧ invariant next ∧
      Visits test effect records base next ∧
      Eval (iterate p callback) n
        (state p base v pr f (Encoding.encodeList id records ++ suffix) [])
        (state p next false true (records.any test) (unread test records suffix) []) := by
  obtain ⟨n, next, hn, hnext, hhistory, hloop⟩ :=
    loop_run_with_on p callback test cost invariant effect validPayload contract
      records suffix base validRecords valid
  refine ⟨1 + (1 + n), next, by omega, hnext, hhistory, ?_⟩
  exact Eval.seq (set_found_eval p base v pr f false _ [])
    (Eval.seq (pop_list_eval p base records suffix v pr) hloop)

end SubexponentialSAT.RecordPrograms

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecCNFMembership
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.size_forCmd _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_equivalent _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_reverse _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_stacks _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_strict _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.addService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.doneExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.errorExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.mulService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushService_halt _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code0 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code1 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code2 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code3 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code4 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Encoded CNF membership building blocks

Fixed ports: source 0, reversed current payload 1, preserved reversed query 2,
query copy 3, and temporary stack 4. Register 4 is the answer; registers 5 and
6 are the outer-list tag and presence flag. Registers 0--3 are work bits.
-/

namespace SubexponentialSAT.ExecCNFMembership

open SubexponentialSAT.BitProgram
open SubexponentialSAT.StructuredCalls

theorem copyQuery_eval (d : Data) (htmp : d.stacks 4 = []) :
    Eval copyQuery (7 * (d.stacks 2).length + 5) d (copied d) := by
  have h := StackRoutines.copyProgram_trace (r := 7) (s := 5)
    2 3 4 0 1 (by decide) (by decide) (by decide) (by decide) d.regs d.stacks htmp
  have hh : step copyQueryProgram
      (StackRoutines.copyResult 7 2 3 0 1 d.regs d.stacks) =
      some ((copied d).withPC none) := by
    simp [step, StackRoutines.copyResult,
      copied, StructuredProgram.State.withPC, execInstr]
  apply Eval.call
  change Computation.Trace (step copyQueryProgram) (7 * (d.stacks 2).length + 5)
    (d.withPC (some 0)) ((copied d).withPC none)
  exact h.trans (.cons hh (.refl _))

theorem clear_eval (port : Fin 5) (d : Data) :
    Eval (clear port) (2 * (d.stacks port).length + 3) d (cleared port d) := by
  have h := StackRoutines.clearProgram_trace (r := 7) (s := 5) port 0 1 d.regs d.stacks
  have hh : step (clearProgram port)
      (StackRoutines.clearResult 2 port 0 1 d.regs d.stacks) =
      some ((cleared port d).withPC none) := by
    simp [step, StackRoutines.clearResult,
      cleared, StructuredProgram.State.withPC, execInstr]
  apply Eval.call
  change Computation.Trace (step (clearProgram port)) (2 * (d.stacks port).length + 3)
    (d.withPC (some 0)) ((cleared port d).withPC none)
  exact h.trans (.cons hh (.refl _))

/-- Actual call traces, not a semantic equality instruction, implement the
callback. The preserved query and source suffix make another iteration safe. -/
theorem callback_eval (d : Data) (hcopy : d.stacks 3 = []) (htmp : d.stacks 4 = []) :
    ∃ n ≤ 20 * ((d.stacks 1).length + (d.stacks 2).length + 1), ∃ e : Data,
      Eval callback n d e ∧
      e.regs 4 = decide (d.stacks 1 = d.stacks 2) ∧
      e.stacks 0 = d.stacks 0 ∧ e.stacks 1 = [] ∧ e.stacks 2 = d.stacks 2 ∧
      e.stacks 3 = [] ∧ e.stacks 4 = [] ∧
      e.regs 5 = d.regs 5 ∧ e.regs 6 = d.regs 6 := by
  obtain ⟨n, hn, e, heval, hanswer, hsource, hquery, htemp, hleft, hright, htag, hpresent⟩ :=
    SubexponentialSAT.ExecClauseCost.membershipEq_eval (copied d)
  simp only [copied_stack_zero, copied_stack_one, copied_stack_two, copied_stack_three,
    copied_stack_four, copied_reg_five, copied_reg_six, hcopy, List.append_nil]
      at hn hanswer hsource hquery htemp hleft hright htag hpresent
  let result := cleared 3 (cleared 1 e)
  let steps := (7 * (d.stacks 2).length + 5) +
    (n + ((2 * (e.stacks 1).length + 3) + (2 * (e.stacks 3).length + 3)))
  refine ⟨steps, ?_, result, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [steps]
    omega
  · apply Eval.seq (copyQuery_eval d htmp)
    apply Eval.seq heval
    apply Eval.seq (clear_eval 1 e)
    simpa [result, cleared, StackRoutines.clearStacks] using clear_eval 3 (cleared 1 e)
  · simpa [result] using hanswer
  · simpa [result, cleared, StackRoutines.clearStacks] using hsource
  · simp [result, cleared, StackRoutines.clearStacks]
  · simpa [result, cleared, StackRoutines.clearStacks] using hquery
  · simp [result]
  · simpa [result, cleared, StackRoutines.clearStacks, htmp] using htemp
  · simpa [result] using htag
  · simpa [result] using hpresent


theorem callback_contract (query : List Bool) :
    RecordPrograms.CallbackContract ports callback (fun bits => decide (bits = query))
      (perRecordCost query) (invariant query) := by
  intro bits tail base hbase
  rcases hbase with ⟨hquery, hcopy, htmp⟩
  let d := RecordPrograms.state ports base false true false tail bits.reverse
  have hd0 : d.stacks 0 = tail := by simp [d, RecordPrograms.state ]
  have hd1 : d.stacks 1 = bits.reverse := by simp [d, RecordPrograms.state ]
  have hd2 : d.stacks 2 = query.reverse := by simp [d, RecordPrograms.state, hquery]
  have hd3 : d.stacks 3 = [] := by simp [d, RecordPrograms.state, hcopy]
  have hd4 : d.stacks 4 = [] := by simp [d, RecordPrograms.state, htmp]
  have hd5 : d.regs 5 = false := by simp [d, RecordPrograms.state ]
  have hd6 : d.regs 6 = true := by simp [d, RecordPrograms.state ]
  obtain ⟨n, hn, e, he, ha, hs, hp, hq, hc, ht, hv, hpr⟩ := callback_eval d hd3 hd4
  have heq : e.regs 4 = decide (bits = query) := by simpa [hd1, hd2] using ha
  have es : e.stacks 0 = tail := hs.trans hd0
  have ev : e.regs 5 = false := hv.trans hd5
  have epr : e.regs 6 = true := hpr.trans hd6
  have eState : RecordPrograms.state ports e false true (decide (bits = query)) tail [] = e :=
    RecordPrograms.state_eq_self ports e _ _ _ _ _ ev epr heq es hp
  refine ⟨n, e, ?_, ⟨hq.trans hd2, hc, ht⟩, ?_⟩
  · simpa [perRecordCost, hd1, hd2] using hn
  · rw [eState]
    exact he

/-- Coarse polynomial bound for the iterator's complete per-record budget. -/
theorem budget_le (query : List Bool) (records : List (List Bool)) :
    3 + RecordPrograms.budget (perRecordCost query) records ≤
      (20 * query.length + 30) * (Encoding.encodeList id records).length := by
  induction records with
  | nil => simp [RecordPrograms.budget, Encoding.encodeList]
  | cons bits rest ih =>
    have hstep : 6 * bits.length + perRecordCost query bits + 7 ≤
        (20 * query.length + 30) * (2 * bits.length + 2) := by
      simp only [perRecordCost, Nat.mul_add, Nat.add_mul, Nat.mul_one]
      omega
    simp only [RecordPrograms.budget, Encoding.length_encodeList_cons, id_eq]
    calc
      3 + (6 * bits.length + perRecordCost query bits + 7 +
          RecordPrograms.budget (perRecordCost query) rest)
          = (6 * bits.length + perRecordCost query bits + 7) +
              (3 + RecordPrograms.budget (perRecordCost query) rest) := by omega
      _ ≤ (20 * query.length + 30) * (2 * bits.length + 2) +
          (20 * query.length + 30) * (Encoding.encodeList id rest).length :=
        Nat.add_le_add hstep ih
      _ = (20 * query.length + 30) *
          (2 * bits.length + 2 + (Encoding.encodeList id rest).length) := by
        simp [Nat.mul_add, Nat.add_assoc]


theorem any_eq_membership (query : List Bool) (records : List (List Bool)) :
    records.any (fun bits => decide (bits = query)) = decide (query ∈ records) := by
  induction records with
  | nil => simp
  | cons bits rest ih =>
      rw [List.any_cons, ih]
      simp [eq_comm]

theorem emit_eval (base : Data) (answer : Bool) (source : List Bool) :
    Eval (RecordPrograms.atom (.push 1 4)) 1
      (RecordPrograms.state ports base false true answer source [])
      (RecordPrograms.state ports base false true answer source [answer]) := by
  have h : (StructuredProgram.Atom.push (r := 7) (s := 5) 1 4).eval
      (RecordPrograms.state ports base false true answer source []) =
      RecordPrograms.state ports base false true answer source [answer] := by
    simp [StructuredProgram.Atom.eval, StructuredProgram.Atom.instr, StructuredProgram.State.ofCfg, execInstr,
      RecordPrograms.state ]
  rw [← h]
  exact .base (.atom _ _)

theorem membership_eval (query : List Bool) (records : List (List Bool))
    (suffix : List Bool) (base : Data) (valid : invariant query base) (v pr f : Bool) :
    ∃ (n : ℕ) (next : Data), n ≤ 4 + RecordPrograms.budget (perRecordCost query) records ∧
      invariant query next ∧
      Eval membership n
        (RecordPrograms.state ports base v pr f (Encoding.encodeList id records ++ suffix) [])
        (RecordPrograms.state ports next false true (decide (query ∈ records))
          (RecordPrograms.unread (fun bits => decide (bits = query)) records suffix)
          [decide (query ∈ records)]) := by
  obtain ⟨n, next, hn, hnext, he⟩ := RecordPrograms.iterate_run ports callback
    (fun bits => decide (bits = query)) (perRecordCost query) (invariant query)
    (callback_contract query) records suffix base valid v pr f
  rw [any_eq_membership] at he
  exact ⟨n + 1, next, by omega, hnext, Eval.seq he (emit_eval _ _ _)⟩

theorem membership_runsIn (query : List Bool) (records : List (List Bool))
    (suffix : List Bool) (base : Data) (valid : invariant query base) (v pr f : Bool) :
    ∃ next : Data, invariant query next ∧
      RunsIn membershipProgram
        ((20 * query.length + 30) * (Encoding.encodeList id records).length + 2)
        ((RecordPrograms.state ports base v pr f
          (Encoding.encodeList id records ++ suffix) []).withPC (some membershipProgram.entry))
        ((RecordPrograms.state ports next false true (decide (query ∈ records))
          (RecordPrograms.unread (fun bits => decide (bits = query)) records suffix)
          [decide (query ∈ records)]).withPC none) := by
  obtain ⟨n, next, hn, hnext, he⟩ := membership_eval query records suffix base valid v pr f
  refine ⟨next, hnext, n + 1, ?_, compiled_halt_trace he 0 1⟩
  have hbudget := budget_le query records
  omega


end SubexponentialSAT.ExecCNFMembership

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecCNFSubset
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.size_forCmd _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.contains_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.subset_map _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_equivalent _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_reverse _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_stacks _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_strict _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.Filter.unread_false _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Filter.keep_clauseCode _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.SubexpNormalizeProgram.unread_false _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.addService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.doneExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.errorExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.mulService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpTautologyProgram.oppositePresent_encodeNat _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code0 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code1 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code2 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code3 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code4 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Actual encoded clause subset testing

The fixed program uses ten Boolean registers and eight Boolean stacks. The
source clause is scanned destructively on stack 0. Stack 2 preserves the entire
encoded target clause. All comparisons use the proved encoded membership
program, after a real preserving copy of the target.
-/
namespace SubexponentialSAT.ExecCNFSubset
open SubexponentialSAT.BitProgram SubexponentialSAT.StructuredCalls

theorem copyTarget_eval (d : Data) (htmp : d.stacks 7 = []) :
    Eval copyTarget (7 * (d.stacks 2).length + 5) d (copied d) := by
  have h := StackRoutines.copyProgram_trace (r := 10) (s := 8)
    2 3 7 0 1 (by decide) (by decide) (by decide) (by decide) d.regs d.stacks htmp
  have hh : step copyTargetProgram
      (StackRoutines.copyResult 7 2 3 0 1 d.regs d.stacks) =
      some ((copied d).withPC none) := by
    simp [step, StackRoutines.copyResult, StructuredProgram.State.withPC, execInstr]
  apply Eval.call
  simpa [copyTargetProgram, copied, StructuredProgram.State.withPC, Nat.add_assoc] using
    h.trans (.cons hh (.refl _))

theorem clear_eval (port : Fin 8) (d : Data) :
    Eval (clear port) (2 * (d.stacks port).length + 3) d (cleared port d) := by
  have h := StackRoutines.clearProgram_trace (r := 10) (s := 8) port 0 1 d.regs d.stacks
  have hh : step (clearProgram port)
      (StackRoutines.clearResult 2 port 0 1 d.regs d.stacks) =
      some ((cleared port d).withPC none) := by
    simp [step, StackRoutines.clearResult, StructuredProgram.State.withPC, execInstr]
  apply Eval.call
  simpa [clearProgram, cleared, StructuredProgram.State.withPC, Nat.add_assoc] using
    h.trans (.cons hh (.refl _))

theorem memberReg_injective : Function.Injective memberReg := by
  intro i j h
  apply Fin.ext
  exact congrArg (fun i : Fin 10 => i.val) h

theorem memberStack_injective : Function.Injective memberStack := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [memberStack]

private theorem embed_restricted {r s R S : ℕ}
    (reg : Fin r → Fin R) (stk : Fin s → Fin S)
    (hr : Function.Injective reg) (hs : Function.Injective stk)
    (frame : State R S) :
    embedState reg stk frame ⟨frame.regs ∘ reg, frame.stacks ∘ stk⟩ = frame := by
  cases frame with
  | mk regs stkValues =>
    unfold embedState
    congr 1
    · funext i
      by_cases h : ∃ j, reg j = i
      · obtain ⟨j, rfl⟩ := h
        exact hr.extend_apply _ _ _
      · exact Function.extend_apply' _ _ _ h
    · funext i
      by_cases h : ∃ j, stk j = i
      · obtain ⟨j, rfl⟩ := h
        exact hs.extend_apply _ _ _
      · exact Function.extend_apply' _ _ _ h

theorem unread_length_le (test : List Bool → Bool) (records : List (List Bool)) :
    (RecordPrograms.unread test records []).length ≤ (Encoding.encodeList id records).length := by
  induction records with
  | nil => simp [RecordPrograms.unread, Encoding.encodeList]
  | cons x xs ih =>
    cases h : test x <;>
      simp [RecordPrograms.unread, h, Encoding.length_encodeList_cons] ; omega

/-- The real membership program lifted into the subset caller. Only its assigned
ports change; its output bit and residual sizes are explicit. -/
theorem memberCall_eval (query : List Bool) (records : List (List Bool)) (d : Data)
    (hsrc : d.stacks 3 = Encoding.encodeList id records)
    (hquery : d.stacks 1 = query.reverse) (hout : d.stacks 4 = [])
    (hcopy : d.stacks 5 = []) (htmp : d.stacks 6 = []) :
    ∃ n ≤ (20 * query.length + 30) * (Encoding.encodeList id records).length + 2,
      ∃ e : Data, Eval memberCall n d e ∧
      e.regs 4 = decide (query ∈ records) ∧
      (e.stacks 3).length ≤ (Encoding.encodeList id records).length ∧
      e.stacks 4 = [decide (query ∈ records)] ∧ e.stacks 1 = query.reverse ∧
      e.stacks 5 = [] ∧ e.stacks 6 = [] ∧
      e.stacks 0 = d.stacks 0 ∧ e.stacks 2 = d.stacks 2 ∧ e.stacks 7 = d.stacks 7 ∧
      e.regs 7 = d.regs 7 ∧ e.regs 8 = d.regs 8 ∧ e.regs 9 = d.regs 9 := by
  let a : State 7 5 := ⟨d.regs ∘ memberReg, d.stacks ∘ memberStack⟩
  have hvalid : ExecCNFMembership.invariant query a := by
    exact ⟨hquery, hcopy, htmp⟩
  have hstart : RecordPrograms.state ExecCNFMembership.ports a
      (a.regs 5) (a.regs 6) (a.regs 4) (Encoding.encodeList id records ++ []) [] = a := by
    apply RecordPrograms.state_eq_self
    · rfl
    · rfl
    · rfl
    · simpa [a, memberStack] using hsrc
    · exact hout
  obtain ⟨next, hnext, n, hn, ht⟩ := ExecCNFMembership.membership_runsIn
    query records [] a hvalid (a.regs 5) (a.regs 6) (a.regs 4)
  rw [hstart] at ht
  let b := RecordPrograms.state ExecCNFMembership.ports next false true
    (decide (query ∈ records)) (RecordPrograms.unread (fun bits => decide (bits = query)) records [])
    [decide (query ∈ records)]
  have heval := eval_call_lifted ExecCNFMembership.membershipProgram memberReg memberStack d
    memberReg_injective memberStack_injective ht
  have hea : embedState memberReg memberStack d a = d :=
    embed_restricted _ _ memberReg_injective memberStack_injective d
  rw [hea] at heval
  let e := embedState memberReg memberStack d b
  have hstack (i : Fin 5) : e.stacks (memberStack i) = b.stacks i :=
    embedState_stack _ _ _ _ memberStack_injective i
  have hreg (i : Fin 7) : e.regs (memberReg i) = b.regs i :=
    embedState_register _ _ _ _ memberReg_injective i
  refine ⟨n, hn, e, heval, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change e.regs (memberReg 4) = _
    rw [hreg]
    simp [b, RecordPrograms.state ]
  · change (e.stacks (memberStack 0)).length ≤ _
    rw [hstack]
    simpa [b, RecordPrograms.state, ExecCNFMembership.ports] using
      unread_length_le (fun bits => decide (bits = query)) records
  · change e.stacks (memberStack 1) = _
    rw [hstack]
    simp [b, RecordPrograms.state ]
  · change e.stacks (memberStack 2) = _
    rw [hstack]
    simpa [b, RecordPrograms.state, ExecCNFMembership.ports] using hnext.1
  · change e.stacks (memberStack 3) = _
    rw [hstack]
    simpa [b, RecordPrograms.state, ExecCNFMembership.ports] using hnext.2.1
  · change e.stacks (memberStack 4) = _
    rw [hstack]
    simpa [b, RecordPrograms.state, ExecCNFMembership.ports] using hnext.2.2
  · exact embedState_stack_frame _ _ _ _ _ (by decide)
  · exact embedState_stack_frame _ _ _ _ _ (by decide)
  · exact embedState_stack_frame _ _ _ _ _ (by decide)
  · exact embedState_register_frame _ _ _ _ _ (by decide)
  · exact embedState_register_frame _ _ _ _ _ (by decide)
  · exact embedState_register_frame _ _ _ _ _ (by decide)

theorem mark_eval (d : Data) :
    Eval (RecordPrograms.atom (.bnot 9 4)) 1 d (mark d) := by
  have h : (StructuredProgram.Atom.bnot (r := 10) (s := 8) 9 4).eval d = mark d := by
    rfl
  rw [← h]
  exact .base (.atom _ _)

theorem callback_eval (query : List Bool) (records : List (List Bool)) (d : Data)
    (hquery : d.stacks 1 = query.reverse) (valid : invariant records d) :
    ∃ n ≤ perRecordCost records query, ∃ e : Data,
      Eval callback n d e ∧ invariant records e ∧
      e.regs 9 = !decide (query ∈ records) ∧
      e.stacks 0 = d.stacks 0 ∧ e.stacks 1 = [] ∧
      e.regs 7 = d.regs 7 ∧ e.regs 8 = d.regs 8 := by
  rcases valid with ⟨htarget, hsource, hout, hcopy, htemp, hcopyTemp⟩
  have hsrc : (copied d).stacks 3 = Encoding.encodeList id records := by
    simp [ StackRoutines.copyStacks, htarget, hsource]
  have hq : (copied d).stacks 1 = query.reverse := by
    simpa [copied, StackRoutines.copyStacks] using hquery
  have ho : (copied d).stacks 4 = [] := by
    simpa [copied, StackRoutines.copyStacks] using hout
  have hc : (copied d).stacks 5 = [] := by
    simpa [copied, StackRoutines.copyStacks] using hcopy
  have ht : (copied d).stacks 6 = [] := by
    simpa [copied, StackRoutines.copyStacks] using htemp
  obtain ⟨n, hn, e, he, ha, hs, hp, hq, hc, ht, hzero, htwo, hseven, hr7, hr8, hr9⟩ :=
    memberCall_eval query records (copied d) hsrc hq ho hc ht
  let result := cleared 1 (cleared 4 (cleared 3 (mark e)))
  let steps := (7 * (d.stacks 2).length + 5) +
    (n + (1 + ((2 * (e.stacks 3).length + 3) +
      ((2 * (e.stacks 4).length + 3) + (2 * (e.stacks 1).length + 3)))))
  refine ⟨steps, ?_, result, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [steps, perRecordCost]
    rw [htarget, hp, hq]
    simp only [List.length_cons, List.length_nil, List.length_reverse]
    nlinarith
  · apply Eval.seq (copyTarget_eval d hcopyTemp)
    apply Eval.seq he
    apply Eval.seq (mark_eval e)
    apply Eval.seq (clear_eval 3 (mark e))
    apply Eval.seq (clear_eval 4 (cleared 3 (mark e)))
    simpa [result, cleared, StackRoutines.clearStacks, mark] using
      clear_eval 1 (cleared 4 (cleared 3 (mark e)))
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [result, cleared, StackRoutines.clearStacks, mark, copied,
        StackRoutines.copyStacks, htarget] using htwo
    · simp [result, StackRoutines.clearStacks ]
    · simp [result, StackRoutines.clearStacks ]
    · simpa [result, cleared, StackRoutines.clearStacks, mark] using hc
    · simpa [result, cleared, StackRoutines.clearStacks, mark] using ht
    · simpa [result, cleared, StackRoutines.clearStacks, mark, copied,
        StackRoutines.copyStacks, hcopyTemp] using hseven
  · simp [result, readRegs, ha]
  · simpa [result, cleared, StackRoutines.clearStacks, mark, copied,
      StackRoutines.copyStacks] using hzero
  · simp [result, StackRoutines.clearStacks]
  · simpa [result, cleared, readRegs, mark, copied] using hr7
  · simpa [result, cleared, readRegs, mark, copied] using hr8

theorem callback_contract (records : List (List Bool)) :
    RecordPrograms.CallbackContract ports callback (fun bits => !decide (bits ∈ records))
      (perRecordCost records) (invariant records) := by
  intro bits tail base hbase
  let d := RecordPrograms.state ports base false true false tail bits.reverse
  have hd0 : d.stacks 0 = tail := by simp [d, RecordPrograms.state, ports]
  have hd1 : d.stacks 1 = bits.reverse := by simp [d, RecordPrograms.state, ports]
  have hd7 : d.regs 7 = false := by simp [d, RecordPrograms.state, ports]
  have hd8 : d.regs 8 = true := by simp [d, RecordPrograms.state, ports]
  have hv : invariant records d := by
    simpa [invariant, d, RecordPrograms.state, ports] using hbase
  obtain ⟨n, hn, e, he, hv, ha, hs, hp, h7, h8⟩ := callback_eval bits records d hd1 hv
  have eState : RecordPrograms.state ports e false true (!decide (bits ∈ records)) tail [] = e :=
    RecordPrograms.state_eq_self ports e _ _ _ _ _ (h7.trans hd7) (h8.trans hd8)
      ha (hs.trans hd0) hp
  refine ⟨n, e, hn, hv, ?_⟩
  rw [eState]
  exact he

theorem contains_eq_decide (bits : List Bool) (records : List (List Bool)) :
    ExecCNF.contains bits records = decide (bits ∈ records) := by
  apply Bool.eq_iff_iff.mpr
  simp

theorem not_any_missing (source target : List (List Bool)) :
    (!(source.any (fun bits => !decide (bits ∈ target)))) = ExecCNF.subset source target := by
  induction source with
  | nil => rfl
  | cons bits rest ih =>
    simp only [List.any_cons, Bool.not_or, Bool.not_not, ExecCNF.subset,
      contains_eq_decide, ih]

theorem finish_eval (base : Data) (missing : Bool) (source : List Bool) :
    Eval finish 2 (RecordPrograms.state ports base false true missing source [])
      (RecordPrograms.state ports base false true (!missing) source [!missing]) := by
  have h1 : (StructuredProgram.Atom.bnot (r := 10) (s := 8) 9 9).eval
      (RecordPrograms.state ports base false true missing source []) =
      RecordPrograms.state ports base false true (!missing) source [] := by
    simp [StructuredProgram.Atom.eval, StructuredProgram.Atom.instr, StructuredProgram.State.ofCfg, execInstr,
      RecordPrograms.state, ports]
  have h2 : (StructuredProgram.Atom.push (r := 10) (s := 8) 1 9).eval
      (RecordPrograms.state ports base false true (!missing) source []) =
      RecordPrograms.state ports base false true (!missing) source [!missing] := by
    simp [StructuredProgram.Atom.eval, StructuredProgram.Atom.instr, StructuredProgram.State.ofCfg, execInstr,
      RecordPrograms.state, ports]
  have he1 : Eval (RecordPrograms.atom (.bnot 9 9)) 1
      (RecordPrograms.state ports base false true missing source [])
      (RecordPrograms.state ports base false true (!missing) source []) := by
    rw [← h1]
    exact .base (.atom _ _)
  have he2 : Eval (RecordPrograms.atom (.push 1 9)) 1
      (RecordPrograms.state ports base false true (!missing) source [])
      (RecordPrograms.state ports base false true (!missing) source [!missing]) := by
    rw [← h2]
    exact .base (.atom _ _)
  exact Eval.seq he1 he2

theorem subset_eval (source target : List (List Bool)) (suffix : List Bool)
    (base : Data) (valid : invariant target base) (v pr f : Bool) :
    ∃ (n : ℕ) (next : Data),
      n ≤ 5 + RecordPrograms.budget (perRecordCost target) source ∧
      invariant target next ∧
      Eval subset n
        (RecordPrograms.state ports base v pr f (Encoding.encodeList id source ++ suffix) [])
        (RecordPrograms.state ports next false true (ExecCNF.subset source target)
          (RecordPrograms.unread (fun bits => !decide (bits ∈ target)) source suffix)
          [ExecCNF.subset source target]) := by
  obtain ⟨n, next, hn, hnext, he⟩ := RecordPrograms.iterate_run ports callback
    (fun bits => !decide (bits ∈ target)) (perRecordCost target) (invariant target)
    (callback_contract target) source suffix base valid v pr f
  have hf := finish_eval next (source.any (fun bits => !decide (bits ∈ target)))
    (RecordPrograms.unread (fun bits => !decide (bits ∈ target)) source suffix)
  rw [not_any_missing] at hf
  exact ⟨n + 2, next, by omega, hnext, Eval.seq he hf⟩

/-- The bound accounts for every parsed bit, target copy, membership scan,
cleanup instruction, and loop test in the fixed subset program. -/
theorem budget_le (source target : List (List Bool)) :
    3 + RecordPrograms.budget (perRecordCost target) source ≤
      64 * ((Encoding.encodeList id target).length + 1) *
        (Encoding.encodeList id source).length := by
  induction source with
  | nil => simp only [RecordPrograms.budget, Encoding.encodeList, List.length_cons,
      List.length_nil, Nat.zero_add, Nat.add_zero, Nat.mul_one]; omega
  | cons bits rest ih =>
    have hstep : 6 * bits.length + perRecordCost target bits + 7 ≤
        64 * ((Encoding.encodeList id target).length + 1) * (2 * bits.length + 2) := by
      dsimp [perRecordCost]
      nlinarith
    simp only [RecordPrograms.budget, Encoding.length_encodeList_cons, id_eq]
    calc
      3 + (6 * bits.length + perRecordCost target bits + 7 +
          RecordPrograms.budget (perRecordCost target) rest)
          = (6 * bits.length + perRecordCost target bits + 7) +
              (3 + RecordPrograms.budget (perRecordCost target) rest) := by omega
      _ ≤ 64 * ((Encoding.encodeList id target).length + 1) * (2 * bits.length + 2) +
          64 * ((Encoding.encodeList id target).length + 1) *
            (Encoding.encodeList id rest).length := Nat.add_le_add hstep ih
      _ = _ := by ring

theorem subset_runsIn (source target : List (List Bool)) (suffix : List Bool)
    (base : Data) (valid : invariant target base) (v pr f : Bool) :
    ∃ next : Data, invariant target next ∧
      RunsIn subsetProgram
        (64 * ((Encoding.encodeList id target).length + 1) *
          (Encoding.encodeList id source).length + 3)
        ((RecordPrograms.state ports base v pr f
          (Encoding.encodeList id source ++ suffix) []).withPC (some subsetProgram.entry))
        ((RecordPrograms.state ports next false true (ExecCNF.subset source target)
          (RecordPrograms.unread (fun bits => !decide (bits ∈ target)) source suffix)
          [ExecCNF.subset source target]).withPC none) := by
  obtain ⟨n, next, hn, hnext, he⟩ := subset_eval source target suffix base valid v pr f
  refine ⟨next, hnext, n + 1, ?_, compiled_halt_trace he 0 1⟩
  have hb := budget_le source target
  omega

theorem subset_call (source target : List (List Bool)) (d : Data)
    (hsource : d.stacks 0 = Encoding.encodeList id source) (hout : d.stacks 1 = [])
    (valid : invariant target d) :
    ∃ n ≤ 64 * ((Encoding.encodeList id target).length + 1) *
        (Encoding.encodeList id source).length + 3, ∃ e : Data,
      Eval (.call subsetProgram) n d e ∧ invariant target e ∧
      e.regs 9 = ExecCNF.subset source target ∧
      e.stacks 1 = [ExecCNF.subset source target] ∧
      (e.stacks 0).length ≤ (Encoding.encodeList id source).length := by
  obtain ⟨next, hnxt, n, hn, ht⟩ := subset_runsIn source target [] d valid
    (d.regs 7) (d.regs 8) (d.regs 9)
  have hs : RecordPrograms.state ports d (d.regs 7) (d.regs 8) (d.regs 9)
      (Encoding.encodeList id source ++ []) [] = d := by
    apply RecordPrograms.state_eq_self
    · rfl
    · rfl
    · rfl
    · simpa [ports] using hsource
    · exact hout
  rw [hs] at ht
  refine ⟨n, hn, _, Eval.call subsetProgram ht, ?_, ?_, ?_, ?_⟩
  · simpa [invariant, RecordPrograms.state, ports] using hnxt
  · simp [RecordPrograms.state, ports]
  · simp [RecordPrograms.state, ports]
  · simpa [RecordPrograms.state, ports] using
      unread_length_le (fun bits => !decide (bits ∈ target)) source

end SubexponentialSAT.ExecCNFSubset

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecClauseRelationsProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.size_forCmd _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.contains_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.equivalent_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.strictSubset_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.subset_map _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Filter.keep_clauseCode _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.addService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.doneExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.errorExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.mulService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpTautologyProgram.oppositePresent_encodeNat _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code0 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code1 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code2 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code3 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code4 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Preserving encoded clause relations

Two invocations of the concrete subset tester compute equivalence and strict
inclusion. The original encoded clauses occupy stacks 8 and 9 throughout;
stacks 0 through 7 are empty workspace at both boundaries. Registers 10 and
11 return equivalence and strict inclusion, respectively.
-/

namespace SubexponentialSAT.ExecClauseRelationsProgram

open BitProgram StructuredCalls

theorem regPort_injective : Function.Injective regPort := Fin.castAdd_injective 10 2
theorem stackPort_injective : Function.Injective stackPort := Fin.castAdd_injective 8 2

private theorem embed_restrict (d : Data) :
    embedState regPort stackPort d (restrict d) = d := by
  cases d with
  | mk regs stk =>
    unfold embedState restrict
    congr 1
    · funext i
      by_cases h : ∃ j, regPort j = i
      · obtain ⟨j, rfl⟩ := h
        exact regPort_injective.extend_apply _ _ _
      · exact Function.extend_apply' _ _ _ h
    · funext i
      by_cases h : ∃ j, stackPort j = i
      · obtain ⟨j, rfl⟩ := h
        exact stackPort_injective.extend_apply _ _ _
      · exact Function.extend_apply' _ _ _ h

/-- The subset routine has an actual trace. Its lifted call preserves the two
original clauses and the caller's two saved Boolean flags. -/
theorem subset_eval (source target : List (List Bool)) (d : Data)
    (hs : d.stacks 0 = Encoding.encodeList id source) (ho : d.stacks 1 = [])
    (hv : ExecCNFSubset.invariant target (restrict d)) :
    ∃ n ≤ 64 * ((Encoding.encodeList id target).length + 1) *
        (Encoding.encodeList id source).length + 3, ∃ e : Data,
      Eval (.call subsetProgram) n d e ∧
      ExecCNFSubset.invariant target (restrict e) ∧
      e.regs 9 = ExecCNF.subset source target ∧
      e.stacks 1 = [ExecCNF.subset source target] ∧
      (e.stacks 0).length ≤ (Encoding.encodeList id source).length ∧
      (∀ i : Fin 2, e.stacks (original i) = d.stacks (original i)) ∧
      e.regs 10 = d.regs 10 ∧ e.regs 11 = d.regs 11 := by
  obtain ⟨n, hn, b, he, hb, hr, hout, hlen⟩ :=
    ExecCNFSubset.subset_call source target (restrict d) hs ho hv
  have ht : Trace ExecCNFSubset.subsetProgram n
      ((restrict d).withPC (some ExecCNFSubset.subsetProgram.entry)) (b.withPC none) := by
    cases he with
    | call _ h => exact h
  have heval := eval_call_lifted ExecCNFSubset.subsetProgram regPort stackPort d
    regPort_injective stackPort_injective ht
  rw [embed_restrict] at heval
  let e := embedState regPort stackPort d b
  have hstack (i : Fin 8) : e.stacks (stackPort i) = b.stacks i :=
    embedState_stack _ _ _ _ stackPort_injective i
  have hreg (i : Fin 10) : e.regs (regPort i) = b.regs i :=
    embedState_register _ _ _ _ regPort_injective i
  have hre : restrict e = b := by
    cases b
    unfold restrict
    congr 1
    · funext i; exact hreg i
    · funext i; exact hstack i
  refine ⟨n, hn, e, heval, hre.symm ▸ hb, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hreg 9).trans hr
  · exact (hstack 1).trans hout
  · exact (congrArg List.length (hstack 0)).trans_le hlen
  · intro i
    apply embedState_stack_frame
    fin_cases i <;> decide
  · exact embedState_register_frame _ _ _ _ _ (by decide)
  · exact embedState_register_frame _ _ _ _ _ (by decide)

theorem copy_eval (src dst : Fin 10) (d : Data)
    (hsd : src ≠ dst) (hst : src ≠ 7) (htd : (7 : Fin 10) ≠ dst)
    (htmp : d.stacks 7 = []) :
    Eval (copy src dst) (7 * (d.stacks src).length + 5) d (copied src dst d) := by
  have h := StackRoutines.copyProgram_trace src dst 7 (0 : Fin 12) 1
    hsd hst htd (by decide) d.regs d.stacks htmp
  have hh := StackRoutines.halt_after_trace _ h 7 rfl rfl
  apply Eval.call
  simpa [copied, StackRoutines.copyResult, StructuredProgram.State.withPC,
    StackRoutines.copyProgram, Nat.add_assoc] using hh

theorem clear_eval (port : Fin 10) (d : Data) :
    Eval (clear port) (2 * (d.stacks port).length + 3) d (cleared port d) := by
  have h := StackRoutines.clearProgram_trace port (0 : Fin 12) 1 d.regs d.stacks
  have hh := StackRoutines.halt_after_trace _ h 2 rfl rfl
  apply Eval.call
  simpa [cleared, StackRoutines.clearResult, StructuredProgram.State.withPC,
    StackRoutines.clearProgram, Nat.add_assoc] using hh

/-- A complete directional comparison restores all workspace, so the same
fixed routine can be invoked with the clause ports interchanged. -/
theorem compare_eval (source target : List (List Bool)) (i j : Fin 2) (d : Data)
    (hs : d.stacks (original i) = Encoding.encodeList id source)
    (ht : d.stacks (original j) = Encoding.encodeList id target) (hc : clean d) :
    ∃ n ≤ compareBound source target, ∃ e : Data,
      Eval (compare i j) n d e ∧ clean e ∧
      e.regs 9 = ExecCNF.subset source target ∧
      (∀ k : Fin 2, e.stacks (original k) = d.stacks (original k)) ∧
      e.regs 10 = d.regs 10 ∧ e.regs 11 = d.regs 11 := by
  have hi0 : original i ≠ 0 := by fin_cases i <;> decide
  have hi7 : original i ≠ 7 := by fin_cases i <;> decide
  have hj2 : original j ≠ 2 := by fin_cases j <;> decide
  have hj7 : original j ≠ 7 := by fin_cases j <;> decide
  have hj0 : original j ≠ 0 := by fin_cases j <;> decide
  let a := copied (original i) 0 d
  let b := copied (original j) 2 a
  have hc0 : d.stacks 0 = [] := hc 0
  have hc1 : d.stacks 1 = [] := hc 1
  have hc2 : d.stacks 2 = [] := hc 2
  have hc7 : d.stacks 7 = [] := hc 7
  have ha7 : a.stacks 7 = [] := by simpa [a, copied, StackRoutines.copyStacks] using hc7
  have haj : a.stacks (original j) = Encoding.encodeList id target := by
    simpa [a, copied, StackRoutines.copyStacks, hj0] using ht
  have hb0 : b.stacks 0 = Encoding.encodeList id source := by
    simp [b, a, copied, StackRoutines.copyStacks, hs, hc0]
  have hb1 : b.stacks 1 = [] := by
    simpa [b, a, copied, StackRoutines.copyStacks] using hc1
  have hbv : ExecCNFSubset.invariant target (restrict b) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [restrict, stackPort, b, a, copied, StackRoutines.copyStacks, hj0, ht, hc2]
    · simpa [restrict, stackPort, b, a, copied, StackRoutines.copyStacks] using hc 3
    · simpa [restrict, stackPort, b, a, copied, StackRoutines.copyStacks] using hc 4
    · simpa [restrict, stackPort, b, a, copied, StackRoutines.copyStacks] using hc 5
    · simpa [restrict, stackPort, b, a, copied, StackRoutines.copyStacks] using hc 6
    · simpa [restrict, stackPort, b, a, copied, StackRoutines.copyStacks] using hc 7
  obtain ⟨m, hm, e, he, hv, hr, hout, hlen, hframe, h10, h11⟩ :=
    subset_eval source target b hb0 hb1 hbv
  let result := cleared 2 (cleared 1 (cleared 0 e))
  let count := (7 * (d.stacks (original i)).length + 5) +
    ((7 * (a.stacks (original j)).length + 5) +
      (m + ((2 * (e.stacks 0).length + 3) +
        ((2 * (e.stacks 1).length + 3) + (2 * (e.stacks 2).length + 3)))))
  have he2 : e.stacks 2 = Encoding.encodeList id target := hv.1
  refine ⟨count, ?_, result, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [count, compareBound]
    rw [hs, haj, hout, he2]
    simp only [List.length_cons, List.length_nil]
    nlinarith
  · apply Eval.seq (copy_eval _ _ d hi0 hi7 (by decide) hc7)
    apply Eval.seq (copy_eval _ _ a hj2 hj7 (by decide) ha7)
    apply Eval.seq he
    apply Eval.seq (clear_eval 0 e)
    apply Eval.seq (clear_eval 1 (cleared 0 e))
    simpa [result, cleared, StackRoutines.clearStacks] using
      clear_eval 2 (cleared 1 (cleared 0 e))
  · intro k
    fin_cases k
    · simp [result, cleared, StackRoutines.clearStacks, stackPort]
    · simp [result, cleared, StackRoutines.clearStacks, stackPort]
    · simp [result, cleared, StackRoutines.clearStacks, stackPort]
    · simpa [result, cleared, StackRoutines.clearStacks, restrict, stackPort] using hv.2.1
    · simpa [result, cleared, StackRoutines.clearStacks, restrict, stackPort] using hv.2.2.1
    · simpa [result, cleared, StackRoutines.clearStacks, restrict, stackPort] using hv.2.2.2.1
    · simpa [result, cleared, StackRoutines.clearStacks, restrict, stackPort] using hv.2.2.2.2.1
    · simpa [result, cleared, StackRoutines.clearStacks, restrict, stackPort] using hv.2.2.2.2.2
  · simpa [result, cleared, readRegs] using hr
  · intro k
    have hk0 : original k ≠ 0 := by fin_cases k <;> decide
    have hk1 : original k ≠ 1 := by fin_cases k <;> decide
    have hk2 : original k ≠ 2 := by fin_cases k <;> decide
    simpa [result, cleared, StackRoutines.clearStacks, b, a, copied,
      StackRoutines.copyStacks, hk0, hk1, hk2] using hframe k
  · simpa [result, cleared, readRegs, b, a, copied] using h10
  · simpa [result, cleared, readRegs, b, a, copied] using h11

theorem save_eval (d : Data) : Eval save 1 d (saved d) :=
  .base (.atom _ _)

theorem combine_eval (d : Data) : Eval combine 3 d (combined d) :=
  .seq (.base (.atom _ _)) (.seq (.base (.atom _ _)) (.base (.atom _ _)))

/-- The same execution also exposes the reverse-inclusion failure bit, used
to reject a proposed core that is not contained in a candidate clause. -/
theorem command_eval_all (source target : List (List Bool)) (d : Data)
    (hs : d.stacks 8 = Encoding.encodeList id source)
    (ht : d.stacks 9 = Encoding.encodeList id target) (hc : clean d) :
    ∃ n, n + 1 ≤ bound source target ∧ ∃ e : Data,
      Eval command n d e ∧ clean e ∧
      e.regs 10 = ExecCNF.equivalent source target ∧
      e.regs 11 = ExecCNF.strictSubset source target ∧
      (∀ i : Fin 2, e.stacks (original i) = d.stacks (original i)) ∧
      e.regs 9 = !(ExecCNF.subset target source) := by
  obtain ⟨n, hn, e, he, hclean, hforward, hframe, h10, h11⟩ :=
    compare_eval source target 0 1 d hs ht hc
  have hs' : (saved e).stacks (original 1) = Encoding.encodeList id target :=
    (hframe 1).trans ht
  have ht' : (saved e).stacks (original 0) = Encoding.encodeList id source :=
    (hframe 0).trans hs
  obtain ⟨m, hm, f, hf, hclean', hbackward, hframe', h10', h11'⟩ :=
    compare_eval target source 1 0 (saved e) hs' ht' hclean
  have hremember : f.regs 11 = ExecCNF.subset source target := by
    simpa [saved, hforward] using h11'
  refine ⟨n + (1 + (m + 3)), ?_, combined f,
    Eval.seq he (Eval.seq (save_eval e) (Eval.seq hf (combine_eval f))), ?_, ?_, ?_, ?_, ?_⟩
  · have hle : n + (1 + (m + 3)) + 1 ≤
        compareBound source target + compareBound target source + 5 := by omega
    calc
      n + (1 + (m + 3)) + 1 ≤
          compareBound source target + compareBound target source + 5 := hle
      _ ≤ bound source target := by
        dsimp [bound, compareBound]
        ring_nf
        omega
  · exact hclean'
  · simp [hremember, hbackward, ExecCNF.equivalent]
  · simp [hremember, hbackward, ExecCNF.strictSubset]
  · intro i
    exact (hframe' i).trans (hframe i)
  · simp [hbackward]

theorem program_runsIn_all (source target : List (List Bool)) (d : Data)
    (hs : d.stacks 8 = Encoding.encodeList id source)
    (ht : d.stacks 9 = Encoding.encodeList id target) (hc : clean d) :
    ∃ e : Data, RunsIn program (bound source target)
      (d.withPC (some program.entry)) (e.withPC none) ∧ clean e ∧
      e.regs 10 = ExecCNF.equivalent source target ∧
      e.regs 11 = ExecCNF.strictSubset source target ∧
      (∀ i : Fin 2, e.stacks (original i) = d.stacks (original i)) ∧
      e.regs 9 = !(ExecCNF.subset target source) := by
  obtain ⟨n, hn, e, he, hclean, heq, hstrict, hframe, hreverse⟩ :=
    command_eval_all source target d hs ht hc
  exact ⟨e, ⟨n + 1, hn, compiled_halt_trace he 8 0⟩, hclean, heq, hstrict, hframe, hreverse⟩

theorem encodeList_id_map {α : Type*} (enc : α → List Bool) (xs : List α) :
    Encoding.encodeList id (xs.map enc) = Encoding.encodeList enc xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Encoding.encodeList, ih]

theorem contains_map_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (x : α) (xs : List α) :
    ExecCNF.contains (f x) (xs.map f) = ExecCNF.contains x xs := by
  apply Bool.eq_iff_iff.mpr
  simp only [ExecCNF.contains_true, List.mem_map]
  constructor
  · rintro ⟨a, ha, heq⟩
    exact hf heq ▸ ha
  · intro hx
    exact ⟨x, hx, rfl⟩

theorem subset_map_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (source target : List α) :
    ExecCNF.subset (source.map f) (target.map f) = ExecCNF.subset source target := by
  induction source with
  | nil => rfl
  | cons x xs ih => simp [ExecCNF.subset, contains_map_injective f hf, ih]

theorem equivalent_map_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (source target : List α) :
    ExecCNF.equivalent (source.map f) (target.map f) = ExecCNF.equivalent source target := by
  simp [ExecCNF.equivalent, subset_map_injective f hf]

theorem strictSubset_map_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (source target : List α) :
    ExecCNF.strictSubset (source.map f) (target.map f) = ExecCNF.strictSubset source target := by
  simp [ExecCNF.strictSubset, subset_map_injective f hf]

end SubexponentialSAT.ExecClauseRelationsProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_RecordMappedPrograms
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.size_forCmd _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_stack_self _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_one _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_three _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_two _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_zero _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_equivalent _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_reverse _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_stacks _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_strict _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Actual record iteration over encoded logical values

The instruction sequence is `RecordPrograms.iterate`. The contract below is
required only for payloads emitted by the supplied encoder. It does not ask a
callback for correct behavior on malformed encodings, and it does not install
the encoder, test, or cost function as a machine instruction.
-/

namespace SubexponentialSAT.RecordMappedPrograms

open SubexponentialSAT.BitProgram SubexponentialSAT.StructuredCalls SubexponentialSAT.RecordPrograms

variable {α : Type*} {r s : ℕ}

theorem pop_list_eval (p : Ports r s) (enc : α → List Bool) (base : State r s)
    (values : List α) (suffix : List Bool) (v pr : Bool) :
    Eval (atom (.pop p.source p.tag p.present)) 1
      (state p base v pr false (Encoding.encodeList enc values ++ suffix) [])
      (afterTag p enc base values suffix) := by
  cases values with
  | nil =>
      simpa [Encoding.encodeList, afterTag] using
        RecordPrograms.pop_eval p base v pr false false suffix []
  | cons a rest =>
      simpa [Encoding.encodeList, afterTag, List.append_assoc] using
        RecordPrograms.pop_eval p base v pr false true
          (Encoding.frame (enc a) ++ (Encoding.encodeList enc rest ++ suffix)) []

theorem loop_run (p : Ports r s) (callback : Cmd r s) (enc : α → List Bool)
    (test : α → Bool) (cost : α → ℕ) (invariant : State r s → Prop)
    (contract : Contract p callback enc test cost invariant)
    (values : List α) (suffix : List Bool) (base : State r s)
    (valid : invariant base) :
    ∃ (n : ℕ) (next : State r s), n ≤ 1 + budget enc cost values ∧ invariant next ∧
      Eval (RecordPrograms.loop p callback) n (afterTag p enc base values suffix)
        (state p next false true (values.any test) (unread enc test values suffix) []) := by
  induction values generalizing base with
  | nil =>
      refine ⟨1, base, by simp [budget], valid, ?_⟩
      apply Eval.while_false
      simp [afterTag]
  | cons a rest ih =>
      let tail := Encoding.encodeList enc rest ++ suffix
      obtain ⟨n, middle, hn, hmiddle, hcallback⟩ := contract a tail base valid
      have hreader : Eval (reader p) (6 * (enc a).length + 4)
          (afterTag p enc base (a :: rest) suffix)
          (state p base false true false tail (enc a).reverse) := by
        simpa [afterTag, tail] using reader_eval p base (enc a) tail [] true true false
      have hguard : (afterTag p enc base (a :: rest) suffix).regs p.tag = true := by
        simp [afterTag]
      cases ht : test a with
      | true =>
          have hbranch : Eval
              (.ite p.found (atom (.set p.tag false)) (atom (.pop p.source p.tag p.present))) 2
              (state p middle false true (test a) tail [])
              (state p middle false true true tail []) := by
            rw [ht]
            apply Eval.ite_true (by simp)
            exact set_tag_eval p middle false true true false tail []
          have hbody := Eval.seq hreader (Eval.seq hcallback hbranch)
          have hfinish : Eval (RecordPrograms.loop p callback) 1
              (state p middle false true true tail [])
              (state p middle false true true tail []) := Eval.while_false (by simp)
          have hrun := Eval.while_true hguard hbody hfinish
          refine ⟨(6 * (enc a).length + 4 + (n + 2)) + 1 + 1, middle, ?_, hmiddle, ?_⟩
          · simp only [budget]
            omega
          · simpa [RecordPrograms.loop, body, unread, ht, tail] using hrun
      | false =>
          have hbranch : Eval
              (.ite p.found (atom (.set p.tag false)) (atom (.pop p.source p.tag p.present))) 2
              (state p middle false true (test a) tail [])
              (afterTag p enc middle rest suffix) := by
            rw [ht]
            apply Eval.ite_false (by simp)
            exact pop_list_eval p enc middle rest suffix false true
          have hbody := Eval.seq hreader (Eval.seq hcallback hbranch)
          obtain ⟨m, next, hm, hnext, hrest⟩ := ih middle hmiddle
          have hrun := Eval.while_true hguard hbody hrest
          refine ⟨(6 * (enc a).length + 4 + (n + 2)) + m + 1, next, ?_, hnext, ?_⟩
          · simp only [budget]
            omega
          · simpa [RecordPrograms.loop, body, unread, ht] using hrun

/-- Genuine execution of one fixed iterator over any list of encodable values.
The encoder appears only in the input/output specification and bound. -/
theorem iterate_run (p : Ports r s) (callback : Cmd r s) (enc : α → List Bool)
    (test : α → Bool) (cost : α → ℕ) (invariant : State r s → Prop)
    (contract : Contract p callback enc test cost invariant)
    (values : List α) (suffix : List Bool) (base : State r s)
    (valid : invariant base) (v pr f : Bool) :
    ∃ (n : ℕ) (next : State r s), n ≤ 3 + budget enc cost values ∧ invariant next ∧
      Eval (RecordPrograms.iterate p callback) n
        (state p base v pr f (Encoding.encodeList enc values ++ suffix) [])
        (state p next false true (values.any test) (unread enc test values suffix) []) := by
  obtain ⟨n, next, hn, hnext, hloop⟩ := loop_run p callback enc test cost invariant contract
    values suffix base valid
  refine ⟨1 + (1 + n), next, by omega, hnext, ?_⟩
  exact Eval.seq (set_found_eval p base v pr f false _ [])
    (Eval.seq (pop_list_eval p enc base values suffix v pr) hloop)

theorem unread_length_le (enc : α → List Bool) (test : α → Bool)
    (values : List α) (suffix : List Bool) :
    (unread enc test values suffix).length ≤
      (Encoding.encodeList enc values).length + suffix.length := by
  induction values with
  | nil => simp [unread, Encoding.encodeList]
  | cons a rest ih =>
      cases h : test a <;>
        simp [unread, h, Encoding.length_encodeList_cons] ; omega

/-- A linear bound in the actual encoded input length, provided the callback
bound is linear in its current encoded payload length. -/
theorem program_budget_le_input (enc : α → List Bool) (cost : α → ℕ)
    (values : List α) (a b : ℕ)
    (hcost : ∀ x ∈ values, cost x ≤ a * (enc x).length + b) :
    4 + budget enc cost values ≤
      (a + b + 17) * ((Encoding.encodeList enc values).length + 1) := by
  induction values with
  | nil => simp [budget, Encoding.encodeList]; omega
  | cons x xs ih =>
      have hx := hcost x (by simp)
      have ht := ih (fun y hy => hcost y (by simp [hy]))
      simp only [budget, Encoding.length_encodeList_cons]
      nlinarith

end SubexponentialSAT.RecordMappedPrograms

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecClauseRelationScan
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.size_forCmd _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseFiltersProgram.decodeClause_encodeClause _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseFiltersProgram.keep_encodeClause _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecPetalFamilyProgram.mapPayload_encodeClause _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.addService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.doneExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.errorExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.mulService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushService_halt _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code0 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code1 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code2 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code3 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code4 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Actual clause-relation scans over encoded formulas

All modes use a fixed finite Boolean program. An outer record iterator parses
each encoded clause, then invokes the concrete preserving clause-relation
program. The query clause is preserved for callers that subsequently emit it.
-/
namespace SubexponentialSAT.ExecClauseRelationScan
open BitProgram StructuredCalls

theorem regPort_injective : Function.Injective regPort := Fin.castAdd_injective 12 3
theorem stackPort_injective : Function.Injective stackPort := Fin.castAdd_injective 10 2

private theorem embed_restrict (d : Data) :
    embedState regPort stackPort d (restrict d) = d := by
  cases d with
  | mk regs stk =>
    unfold embedState restrict
    congr 1
    · funext i
      by_cases h : ∃ j, regPort j = i
      · obtain ⟨j, rfl⟩ := h
        exact regPort_injective.extend_apply _ _ _
      · exact Function.extend_apply' _ _ _ h
    · funext i
      by_cases h : ∃ j, stackPort j = i
      · obtain ⟨j, rfl⟩ := h
        exact stackPort_injective.extend_apply _ _ _
      · exact Function.extend_apply' _ _ _ h

theorem relation_eval (C Q : Clause) (d : Data)
    (hc : d.stacks 8 = encodeClause C) (hq : d.stacks 9 = encodeClause Q)
    (hw : clean d) :
    ∃ n ≤ ExecClauseRelationsProgram.bound C Q, ∃ e : Data,
      Eval (.call relationProgram) n d e ∧ clean e ∧
      (∀ mode, e.regs (resultRegister mode) = test mode C Q) ∧
      e.stacks 8 = d.stacks 8 ∧ e.stacks 9 = d.stacks 9 ∧
      e.stacks 10 = d.stacks 10 ∧ e.stacks 11 = d.stacks 11 ∧
      e.regs 12 = d.regs 12 ∧ e.regs 13 = d.regs 13 ∧ e.regs 14 = d.regs 14 := by
  have hclean : ExecClauseRelationsProgram.clean (restrict d) := hw
  obtain ⟨b, ⟨n, hn, ht⟩, hb, heq, hstrict, hframe, hreverse⟩ :=
    ExecClauseRelationsProgram.program_runsIn_all C Q (restrict d) hc hq hclean
  have heval := eval_call_lifted ExecClauseRelationsProgram.program regPort stackPort d
    regPort_injective stackPort_injective ht
  rw [embed_restrict] at heval
  let e := embedState regPort stackPort d b
  have hstack (i : Fin 10) : e.stacks (stackPort i) = b.stacks i :=
    embedState_stack _ _ _ _ stackPort_injective i
  have hreg (i : Fin 12) : e.regs (regPort i) = b.regs i :=
    embedState_register _ _ _ _ regPort_injective i
  refine ⟨n, hn, e, heval, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (hstack (Fin.castAdd 2 i)).trans (hb i)
  · intro mode
    cases mode with
    | equivalent => exact (hreg 10).trans heq
    | strictSubset => exact (hreg 11).trans hstrict
    | missingCore => exact (hreg 9).trans hreverse
  · exact (hstack 8).trans (hframe 0)
  · exact (hstack 9).trans (hframe 1)
  · exact embedState_stack_frame _ _ _ _ _ (by decide)
  · exact embedState_stack_frame _ _ _ _ _ (by decide)
  · exact embedState_register_frame _ _ _ _ _ (by decide)
  · exact embedState_register_frame _ _ _ _ _ (by decide)
  · exact embedState_register_frame _ _ _ _ _ (by decide)

theorem transfer_eval (d : Data) :
    Eval transfer (3 * (d.stacks 11).length + 3) d (transferred d) := by
  have h := StackRoutines.transferProgram_trace (r := 15) (s := 12)
    11 8 0 1 (by decide) (by decide) d.regs d.stacks
  have hh := StackRoutines.halt_after_trace _ h 3 rfl rfl
  apply Eval.call
  simpa [transferred, transferProgram, StackRoutines.transferResult,
    StructuredProgram.State.withPC, Nat.add_assoc] using hh

theorem clearCandidate_eval (d : Data) :
    Eval clearCandidate (2 * (d.stacks 8).length + 3) d (cleared d) := by
  have h := StackRoutines.clearProgram_trace (r := 15) (s := 12) 8 0 1 d.regs d.stacks
  have hh := StackRoutines.halt_after_trace _ h 2 rfl rfl
  apply Eval.call
  simpa [cleared, StackRoutines.clearResult, StructuredProgram.State.withPC,
    StackRoutines.clearProgram, Nat.add_assoc] using hh

theorem mark_eval (mode : Mode) (d : Data) :
    Eval (RecordPrograms.atom (.copy 14 (resultRegister mode))) 1 d (marked mode d) :=
  .base (.atom _ _)

theorem callback_eval (mode : Mode) (C Q : Clause) (d : Data)
    (hp : d.stacks 11 = (encodeClause C).reverse) (valid : invariant Q d) :
    ∃ n ≤ perClauseCost Q (encodeClause C), ∃ e : Data,
      Eval (callback mode) n d e ∧ invariant Q e ∧ e.regs 14 = test mode C Q ∧
      e.stacks 10 = d.stacks 10 ∧ e.stacks 11 = [] ∧
      e.regs 12 = d.regs 12 ∧ e.regs 13 = d.regs 13 := by
  obtain ⟨hq, hw⟩ := valid
  have h8 : d.stacks 8 = [] := hw 8
  have hc : (transferred d).stacks 8 = encodeClause C := by
    simp [transferred, StackRoutines.transferStacks, hp, h8]
  have hq' : (transferred d).stacks 9 = encodeClause Q := by
    simpa [transferred, StackRoutines.transferStacks] using hq
  have hw' : clean (transferred d) := by
    intro i
    have h := hw (Fin.castAdd 1 i)
    have hcast : Fin.castAdd 3 (Fin.castAdd 1 i) = Fin.castAdd 4 i := Fin.ext rfl
    rw [hcast] at h
    have hi8 : Fin.castAdd 4 i ≠ (8 : Fin 12) := by
      intro h
      have hv : i.val = 8 := congrArg Fin.val h
      omega
    have hi11 : Fin.castAdd 4 i ≠ (11 : Fin 12) := by
      intro h
      have hv : i.val = 11 := congrArg Fin.val h
      omega
    simpa [transferred, StackRoutines.transferStacks, hi8, hi11] using h
  obtain ⟨n, hn, e, he, hclean, hanswer, h8e, h9e, h10e, h11e, h12e, h13e, h14e⟩ :=
    relation_eval C Q (transferred d) hc hq' hw'
  let result := cleared (marked mode e)
  let count := (3 * (d.stacks 11).length + 3) +
    (n + (1 + (2 * (e.stacks 8).length + 3)))
  refine ⟨count, ?_, result, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [count, perClauseCost]
    rw [hp, h8e, hc]
    simp only [List.length_reverse]
    dsimp [ExecClauseRelationsProgram.bound, encodeClause] at hn ⊢
    have hfactor : (Encoding.encodeList id C).length + 1 ≤
        ((Encoding.encodeList id C).length + 1) *
          ((Encoding.encodeList id Q).length + 1) := by
      calc
        (Encoding.encodeList id C).length + 1 =
            ((Encoding.encodeList id C).length + 1) * 1 := by omega
        _ ≤ ((Encoding.encodeList id C).length + 1) *
            ((Encoding.encodeList id Q).length + 1) := by
          exact Nat.mul_le_mul_left _ (by omega)
    simp only [Nat.mul_assoc] at hn ⊢
    omega
  · exact Eval.seq (transfer_eval d)
      (Eval.seq he (Eval.seq (mark_eval mode e) (clearCandidate_eval (marked mode e))))
  · refine ⟨?_, ?_⟩
    · simpa [result, cleared, marked, StackRoutines.clearStacks] using h9e.trans hq'
    · intro i
      by_cases hi : i.val = 8
      · have hi' : Fin.castAdd 3 i = (8 : Fin 12) := Fin.ext hi
        simp [hi', result, cleared, StackRoutines.clearStacks]
      · have hil : i.val < 8 := by omega
        have h := hclean ⟨i.val, hil⟩
        have hcast : Fin.castAdd 4 (⟨i.val, hil⟩ : Fin 8) =
            Fin.castAdd 3 i := Fin.ext rfl
        rw [hcast] at h
        have hi8 : Fin.castAdd 3 i ≠ (8 : Fin 12) := by
          intro h
          have hv : i.val = 8 := congrArg Fin.val h
          omega
        simpa [result, cleared, marked, StackRoutines.clearStacks, hi8] using h
  · simpa [result, cleared, readRegs, marked] using hanswer mode
  · simpa [result, cleared, marked, StackRoutines.clearStacks, transferred,
      StackRoutines.transferStacks] using h10e
  · simpa [result, cleared, marked, StackRoutines.clearStacks, transferred,
      StackRoutines.transferStacks] using h11e
  · simpa [result, cleared, marked, readRegs, transferred] using h12e
  · simpa [result, cleared, marked, readRegs, transferred] using h13e

theorem callback_contract (mode : Mode) (Q : Clause) :
    RecordMappedPrograms.Contract ports (callback mode) encodeClause
      (fun C => test mode C Q) (fun C => perClauseCost Q (encodeClause C)) (invariant Q) := by
  intro C tail base hbase
  let d := RecordPrograms.state ports base false true false tail (encodeClause C).reverse
  have hd10 : d.stacks 10 = tail := by simp [d, RecordPrograms.state, ports]
  have hd11 : d.stacks 11 = (encodeClause C).reverse := by
    simp [d, RecordPrograms.state, ports]
  have hd12 : d.regs 12 = false := by simp [d, RecordPrograms.state, ports]
  have hd13 : d.regs 13 = true := by simp [d, RecordPrograms.state, ports]
  have hv : invariant Q d := by
    refine ⟨?_, ?_⟩
    · simpa [d, RecordPrograms.state, ports] using hbase.1
    · intro i
      have hi10 : Fin.castAdd 3 i ≠ (10 : Fin 12) := by
        intro h
        have hv : i.val = 10 := congrArg Fin.val h
        omega
      have hi11 : Fin.castAdd 3 i ≠ (11 : Fin 12) := by
        intro h
        have hv : i.val = 11 := congrArg Fin.val h
        omega
      simpa [d, RecordPrograms.state, ports, hi10, hi11] using hbase.2 i
  obtain ⟨n, hn, e, he, hv, ha, h10, h11, h12, h13⟩ := callback_eval mode C Q d hd11 hv
  have heState : RecordPrograms.state ports e false true (test mode C Q) tail [] = e :=
    RecordPrograms.state_eq_self ports e _ _ _ _ _ (h12.trans hd12) (h13.trans hd13)
      ha (h10.trans hd10) h11
  refine ⟨n, e, hn, hv, ?_⟩
  rw [heState]
  exact he

theorem emit_eval (base : Data) (answer : Bool) (source : List Bool) :
    Eval (RecordPrograms.atom (.push 11 14)) 1
      (RecordPrograms.state ports base false true answer source [])
      (RecordPrograms.state ports base false true answer source [answer]) := by
  have h : (StructuredProgram.Atom.push (r := 15) (s := 12) 11 14).eval
      (RecordPrograms.state ports base false true answer source []) =
      RecordPrograms.state ports base false true answer source [answer] := by
    simp [StructuredProgram.Atom.eval, StructuredProgram.Atom.instr, StructuredProgram.State.ofCfg, execInstr,
      RecordPrograms.state, ports]
  rw [← h]
  exact .base (.atom _ _)

theorem command_eval (mode : Mode) (F : Formula) (Q : Clause) (suffix : List Bool)
    (base : Data) (valid : invariant Q base) (v pr f : Bool) :
    ∃ (n : ℕ) (next : Data),
      n ≤ 4 + RecordMappedPrograms.budget encodeClause
        (fun C => perClauseCost Q (encodeClause C)) F ∧ invariant Q next ∧
      Eval (command mode) n
        (RecordPrograms.state ports base v pr f (encodeFormula F ++ suffix) [])
        (RecordPrograms.state ports next false true (F.any (fun C => test mode C Q))
          (RecordMappedPrograms.unread encodeClause (fun C => test mode C Q) F suffix)
          [F.any (fun C => test mode C Q)]) := by
  obtain ⟨n, next, hn, hnext, he⟩ := RecordMappedPrograms.iterate_run ports (callback mode)
    encodeClause (fun C => test mode C Q) (fun C => perClauseCost Q (encodeClause C))
    (invariant Q) (callback_contract mode Q) F suffix base valid v pr f
  exact ⟨n + 1, next, by omega, hnext, Eval.seq he (emit_eval _ _ _)⟩

theorem budget_le (F : Formula) (Q : Clause) :
    4 + RecordMappedPrograms.budget encodeClause
        (fun C => perClauseCost Q (encodeClause C)) F ≤
      400 * ((encodeClause Q).length + 1) * ((encodeFormula F).length + 1) := by
  have hb := RecordMappedPrograms.program_budget_le_input encodeClause
    (fun C => perClauseCost Q (encodeClause C)) F
    (180 * ((encodeClause Q).length + 1)) (180 * ((encodeClause Q).length + 1)) (by
      intro C _
      dsimp [perClauseCost]
      nlinarith)
  dsimp [encodeFormula] at ⊢
  nlinarith

theorem program_call (mode : Mode) (F : Formula) (Q : Clause) (d : Data)
    (hs : d.stacks 10 = encodeFormula F) (hp : d.stacks 11 = [])
    (hv : invariant Q d) :
    ∃ n ≤ bound F Q, ∃ e : Data,
      Eval (.call (program mode)) n d e ∧ invariant Q e ∧
      e.regs 14 = F.any (fun C => test mode C Q) ∧
      e.stacks 11 = [F.any (fun C => test mode C Q)] ∧
      (e.stacks 10).length ≤ (encodeFormula F).length := by
  obtain ⟨n, next, hn, hnext, he⟩ := command_eval mode F Q [] d hv
    (d.regs 12) (d.regs 13) (d.regs 14)
  have hstart : RecordPrograms.state ports d (d.regs 12) (d.regs 13) (d.regs 14)
      (encodeFormula F ++ []) [] = d := by
    apply RecordPrograms.state_eq_self
    · rfl
    · rfl
    · rfl
    · rw [show ports.source = (10 : Fin 12) from rfl]
      simpa only [List.append_nil] using hs
    · exact hp
  rw [hstart] at he
  have ht := compiled_halt_trace he 10 11
  refine ⟨n + 1, ?_, _, Eval.call (program mode) ht, ?_, ?_, ?_, ?_⟩
  · have hb := budget_le F Q
    dsimp [bound]
    omega
  · refine ⟨?_, ?_⟩
    · simpa [RecordPrograms.state, ports] using hnext.1
    · intro i
      have hi10 : Fin.castAdd 3 i ≠ (10 : Fin 12) := by
        intro h
        have hv : i.val = 10 := congrArg Fin.val h
        omega
      have hi11 : Fin.castAdd 3 i ≠ (11 : Fin 12) := by
        intro h
        have hv : i.val = 11 := congrArg Fin.val h
        omega
      simpa [RecordPrograms.state, ports, hi10, hi11] using hnext.2 i
  · simp [RecordPrograms.state, ports]
  · simp [RecordPrograms.state, ports]
  · simpa [RecordPrograms.state, ports, encodeFormula] using
      RecordMappedPrograms.unread_length_le encodeClause (fun C => test mode C Q) F []

end SubexponentialSAT.ExecClauseRelationScan

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecClauseRelationScanPreserve
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.size_forCmd _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseFiltersProgram.decodeClause_encodeClause _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseFiltersProgram.keep_encodeClause _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecPetalFamilyProgram.mapPayload_encodeClause _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.addService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.doneExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.errorExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.mulService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushService_halt _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code0 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code1 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code2 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code3 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code4 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-! A preserving wrapper for repeated clause-vs-formula scans. A real copy of
the full formula is scanned, and its residual copy is explicitly cleared. -/
namespace SubexponentialSAT.ExecClauseRelationScan.Preserving
open BitProgram StructuredCalls

theorem stackPort_injective : Function.Injective stackPort := Fin.castAdd_injective 12 1

private theorem embed_restrict (d : Data) :
    embedState id stackPort d (restrict d) = d := by
  cases d with
  | mk regs stk =>
    unfold embedState restrict
    congr 1
    · funext i
      exact Function.injective_id.extend_apply _ _ i
    · funext i
      by_cases h : ∃ j, stackPort j = i
      · obtain ⟨j, rfl⟩ := h
        exact stackPort_injective.extend_apply _ _ _
      · exact Function.extend_apply' _ _ _ h

theorem scan_eval (mode : Mode) (F : Formula) (Q : Clause) (d : Data)
    (hs : d.stacks 10 = encodeFormula F) (hp : d.stacks 11 = [])
    (hv : ExecClauseRelationScan.invariant Q (restrict d)) :
    ∃ n ≤ ExecClauseRelationScan.bound F Q, ∃ e : Data,
      Eval (.call (scanner mode)) n d e ∧
      ExecClauseRelationScan.invariant Q (restrict e) ∧
      e.regs 14 = F.any (fun C => test mode C Q) ∧
      e.stacks 11 = [F.any (fun C => test mode C Q)] ∧
      (e.stacks 10).length ≤ (encodeFormula F).length ∧
      e.stacks 12 = d.stacks 12 := by
  obtain ⟨n, hn, b, he, hb, hr, hout, hlen⟩ :=
    ExecClauseRelationScan.program_call mode F Q (restrict d) hs hp hv
  have ht : Trace (ExecClauseRelationScan.program mode) n
      ((restrict d).withPC (some (ExecClauseRelationScan.program mode).entry))
      (b.withPC none) := by
    cases he with
    | call _ h => exact h
  have heval := eval_call_lifted (ExecClauseRelationScan.program mode) id stackPort d
    Function.injective_id stackPort_injective ht
  rw [embed_restrict] at heval
  let e := embedState id stackPort d b
  have hstack (i : Fin 12) : e.stacks (stackPort i) = b.stacks i :=
    embedState_stack _ _ _ _ stackPort_injective i
  have hreg (i : Fin 15) : e.regs i = b.regs i :=
    embedState_register _ _ _ _ Function.injective_id i
  have hre : restrict e = b := by
    cases b
    unfold restrict
    congr 1
    · funext i; exact hreg i
    · funext i; exact hstack i
  exact ⟨n, hn, e, heval, hre.symm ▸ hb, (hreg 14).trans hr,
    (hstack 11).trans hout, (congrArg List.length (hstack 10)).trans_le hlen,
    embedState_stack_frame _ _ _ _ _ (by decide)⟩

theorem copyFormula_eval (d : Data) (htmp : d.stacks 8 = []) :
    Eval copyFormula (7 * (d.stacks 12).length + 5) d (copied d) := by
  have h := StackRoutines.copyProgram_trace (r := 15) (s := 13)
    12 10 8 0 1 (by decide) (by decide) (by decide) (by decide) d.regs d.stacks htmp
  have hh := StackRoutines.halt_after_trace _ h 7 rfl rfl
  apply Eval.call
  simpa [copied, StackRoutines.copyResult, StructuredProgram.State.withPC,
    StackRoutines.copyProgram, Nat.add_assoc] using hh

theorem clearSource_eval (d : Data) :
    Eval clearSource (2 * (d.stacks 10).length + 3) d (cleared d) := by
  have h := StackRoutines.clearProgram_trace (r := 15) (s := 13) 10 0 1 d.regs d.stacks
  have hh := StackRoutines.halt_after_trace _ h 2 rfl rfl
  apply Eval.call
  simpa [cleared, StackRoutines.clearResult, StructuredProgram.State.withPC,
    StackRoutines.clearProgram, Nat.add_assoc] using hh

/-- Both the original formula and query survive the scan. Only the output
singleton must be consumed before invoking another preserving scan. -/
theorem command_eval (mode : Mode) (F : Formula) (Q : Clause) (d : Data)
    (valid : invariant F Q d) (hout : d.stacks 11 = []) :
    ∃ n, n + 1 ≤ bound F Q ∧ ∃ e : Data,
      Eval (command mode) n d e ∧ invariant F Q e ∧
      e.regs 14 = F.any (fun C => test mode C Q) ∧
      e.stacks 11 = [F.any (fun C => test mode C Q)] := by
  obtain ⟨hformula, hbase, hsource⟩ := valid
  have htmp : d.stacks 8 = [] := hbase.2 8
  have hs : (copied d).stacks 10 = encodeFormula F := by
    simp [copied, StackRoutines.copyStacks, hformula, hsource]
  have hp : (copied d).stacks 11 = [] := by
    simpa [copied, StackRoutines.copyStacks] using hout
  have hv : ExecClauseRelationScan.invariant Q (restrict (copied d)) := by
    refine ⟨?_, ?_⟩
    · simpa [restrict, stackPort, copied, StackRoutines.copyStacks] using hbase.1
    · intro i
      have hi10 : stackPort (Fin.castAdd 3 i) ≠ (10 : Fin 13) := by
        intro h
        have hv : i.val = 10 := congrArg Fin.val h
        omega
      simpa [restrict, copied, StackRoutines.copyStacks, hi10] using hbase.2 i
  obtain ⟨n, hn, e, he, hv, hr, hp, hlen, hf⟩ := scan_eval mode F Q (copied d) hs hp hv
  let result := cleared e
  let count := (7 * (d.stacks 12).length + 5) + (n + (2 * (e.stacks 10).length + 3))
  refine ⟨count, ?_, result, Eval.seq (copyFormula_eval d htmp) (Eval.seq he (clearSource_eval e)),
    ?_, ?_, ?_⟩
  · dsimp [count, bound]
    rw [hformula]
    dsimp [ExecClauseRelationScan.bound] at hn
    have hmargin :
        400 * ((encodeClause Q).length + 1) * ((encodeFormula F).length + 1) +
            9 * (encodeFormula F).length + 10 ≤
          512 * ((encodeClause Q).length + 1) * ((encodeFormula F).length + 1) := by
      nlinarith only [Nat.zero_le (encodeClause Q).length,
        Nat.zero_le (encodeFormula F).length]
    calc
      7 * (encodeFormula F).length + 5 + (n + (2 * (e.stacks 10).length + 3)) + 1 ≤
          400 * ((encodeClause Q).length + 1) * ((encodeFormula F).length + 1) +
            9 * (encodeFormula F).length + 10 := by omega
      _ ≤ 512 * ((encodeClause Q).length + 1) * ((encodeFormula F).length + 1) := hmargin
  · refine ⟨?_, ?_, ?_⟩
    · simpa [result, cleared, copied, StackRoutines.clearStacks,
        StackRoutines.copyStacks, hformula] using hf
    · refine ⟨?_, ?_⟩
      · simpa [restrict, stackPort, result, cleared, StackRoutines.clearStacks] using hv.1
      · intro i
        have hi10 : stackPort (Fin.castAdd 3 i) ≠ (10 : Fin 13) := by
          intro h
          have hv : i.val = 10 := congrArg Fin.val h
          omega
        simpa [restrict, result, cleared, StackRoutines.clearStacks, hi10] using hv.2 i
    · simp [result, cleared, StackRoutines.clearStacks]
  · simpa [result, cleared, readRegs] using hr
  · simpa [result, cleared, StackRoutines.clearStacks] using hp

theorem program_runsIn (mode : Mode) (F : Formula) (Q : Clause) (d : Data)
    (valid : invariant F Q d) (hout : d.stacks 11 = []) :
    ∃ e : Data, RunsIn (program mode) (bound F Q)
      (d.withPC (some (program mode).entry)) (e.withPC none) ∧ invariant F Q e ∧
      e.regs 14 = F.any (fun C => test mode C Q) ∧
      e.stacks 11 = [F.any (fun C => test mode C Q)] := by
  obtain ⟨n, hn, e, he, hv, hr, hp⟩ := command_eval mode F Q d valid hout
  exact ⟨e, ⟨n + 1, hn, compiled_halt_trace he 12 11⟩, hv, hr, hp⟩

end SubexponentialSAT.ExecClauseRelationScan.Preserving

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecClauseRelationScanEncoding
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-! Exact natural-code interfaces for the fixed encoded relation scanner. -/
namespace SubexponentialSAT.ExecClauseRelationScan
open BitProgram StructuredCalls

theorem test_codes (mode : Mode) (C Q : List ℕ) :
    test mode (codeClause C) (codeClause Q) = codeTest mode C Q := by
  cases mode <;>
    simp only [test, codeTest, codeClause,
      ExecClauseRelationsProgram.equivalent_map_injective Encoding.encodeNat
        Encoding.encodeNat_injective,
      ExecClauseRelationsProgram.strictSubset_map_injective Encoding.encodeNat
        Encoding.encodeNat_injective,
      ExecClauseRelationsProgram.subset_map_injective Encoding.encodeNat
        Encoding.encodeNat_injective]

theorem encodeClause_codes (C : List ℕ) :
    encodeClause (codeClause C) = Encoding.encodeList Encoding.encodeNat C :=
  ExecClauseRelationsProgram.encodeList_id_map _ _

theorem encodeFormula_codes (F : List (List ℕ)) :
    encodeFormula (codeFormula F) =
      Encoding.encodeList (Encoding.encodeList Encoding.encodeNat) F := by
  induction F with
  | nil => rfl
  | cons C F ih =>
    simp only [encodeFormula, codeFormula, List.map_cons, Encoding.encodeList,
      encodeClause_codes]
    exact congrArg (fun tail => true :: Encoding.frame
      (Encoding.encodeList Encoding.encodeNat C) ++ tail) ih

end SubexponentialSAT.ExecClauseRelationScan

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ProgramFrames
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-! Extensional frame rules for connecting finite programs on fixed ports. -/

namespace SubexponentialSAT.ProgramLinking

open BitProgram

/-- Identify an embedded configuration by its assigned ports and its frame.
This is a proof rule; the executable table uses the finite port maps directly. -/
theorem embedCfg_eq_of_ports {r s l R S L : ℕ}
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (label : Fin l → Fin L) (returnPc : Option (Fin L))
    (frame target : Cfg R S L) (source : Cfg r s l)
    (hr : Function.Injective register) (hs : Function.Injective stack)
    (hpc : relocatePc label returnPc source.pc = target.pc)
    (hreg : ∀ i, target.regs (register i) = source.regs i)
    (hregFrame : ∀ i, (¬ ∃ j, register j = i) → target.regs i = frame.regs i)
    (hstack : ∀ i, target.stacks (stack i) = source.stacks i)
    (hstackFrame : ∀ i, (¬ ∃ j, stack j = i) → target.stacks i = frame.stacks i) :
    embedCfg register stack label returnPc frame source = target := by
  have hregs : (embedCfg register stack label returnPc frame source).regs = target.regs := by
    funext i
    classical
    by_cases hi : ∃ j, register j = i
    · obtain ⟨j, rfl⟩ := hi
      exact (embedCfg_register register stack label returnPc frame source hr j).trans
        (hreg j).symm
    · exact (embedCfg_register_frame register stack label returnPc frame source i hi).trans
        (hregFrame i hi).symm
  have hstacks : (embedCfg register stack label returnPc frame source).stacks = target.stacks := by
    funext i
    classical
    by_cases hi : ∃ j, stack j = i
    · obtain ⟨j, rfl⟩ := hi
      exact (embedCfg_stack register stack label returnPc frame source hs j).trans
        (hstack j).symm
    · exact (embedCfg_stack_frame register stack label returnPc frame source i hi).trans
        (hstackFrame i hi).symm
  cases target
  cases he : embedCfg register stack label returnPc frame source
  simp_all [embedCfg]

end SubexponentialSAT.ProgramLinking

namespace SubexponentialSAT.StructuredCalls

/-- The corresponding data-only frame rule for structured subroutine calls. -/
theorem embedState_eq_of_ports {r s R S : ℕ}
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (frame target : State R S) (source : State r s)
    (hr : Function.Injective register) (hs : Function.Injective stack)
    (hreg : ∀ i, target.regs (register i) = source.regs i)
    (hregFrame : ∀ i, (¬ ∃ j, register j = i) → target.regs i = frame.regs i)
    (hstack : ∀ i, target.stacks (stack i) = source.stacks i)
    (hstackFrame : ∀ i, (¬ ∃ j, stack j = i) → target.stacks i = frame.stacks i) :
    embedState register stack frame source = target := by
  have h := ProgramLinking.embedCfg_eq_of_ports register stack (id : Fin 1 → Fin 1) none
    (frame.withPC none) (target.withPC none) (source.withPC none) hr hs rfl
    hreg hregFrame hstack hstackFrame
  exact congrArg StructuredProgram.State.ofCfg h

end SubexponentialSAT.StructuredCalls

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SubexpPostfixControl
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.compiled_exit _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.compiled_site _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Concrete postfix instruction dispatch and literal push

The fixed prefix tags are push `0`, add `10`, and multiply `11`.
A push tag is followed by an `Encoding.frame` coefficient payload. End of
the code stack ends the instruction stream. The base dispatcher exposes
explicit service exits. The linked program implements literal push through
the actual frame parser and a Boolean-stack encoding loop; scalar arithmetic
remains at explicit service boundaries.

Registers: 0 last bit, 1 successful-pop flag, 2 binary-operation flag.
Stacks: 0 serialized code, 1 unary operand depth, 2 framed operand data.
The operand data stack is preserved throughout dispatch. On a successful
dispatch the depth stack has already been adjusted for the pending service.
The linked literal service uses stack 3 as initially empty scratch and returns
to dispatch with that scratch empty and the framed operand list updated.
-/

namespace SubexponentialSAT.SubexpPostfixControl

open BitProgram

/-! ## Serialization of the existing postfix instruction type -/

/-! ## Literal-push service with the framed-list operand ABI -/

theorem escapeBits_append (a b : List Bool) :
    escapeBits (a ++ b) = escapeBits a ++ escapeBits b := by
  induction a with
  | nil => rfl
  | cons a as ih => simp [escapeBits, ih]

theorem frame_eq_escape (bits : List Bool) :
    Encoding.frame bits = escapeBits bits ++ [false] := by
  induction bits with
  | nil => rfl
  | cons b bs ih => simp [Encoding.frame_cons, escapeBits, ih]

theorem literalService_encode_cycle (b v p op : Bool) (code depth operands scratch : List Bool) :
    Trace literalService 5
      (cfg4 (some 9) v p op code depth operands (b :: scratch))
      (cfg4 (some 9) true true op code depth (true :: b :: operands) scratch) := by
  refine .cons (b := cfg4 (some 10) b true op code depth operands scratch) ?_ ?_
  · simp [step, execInstr, cfg4, triple, quadruple, readRegs]
  refine .cons (b := cfg4 (some 11) b true op code depth operands scratch) ?_ ?_
  · simp [step, execInstr, cfg4, triple, quadruple]
  refine .cons (b := cfg4 (some 12) b true op code depth (b :: operands) scratch) ?_ ?_
  · simp [step, execInstr, cfg4, triple, quadruple]
  refine .cons (b := cfg4 (some 13) true true op code depth (b :: operands) scratch) ?_ ?_
  · simp [step, execInstr, cfg4, triple, quadruple]
  refine .cons ?_ (.refl _)
  simp [step, execInstr, cfg4, triple, quadruple]

theorem literalService_encode_loop (scratch code depth operands : List Bool) (v p op : Bool) :
    Trace literalService (5 * scratch.length + 2)
      (cfg4 (some 9) v p op code depth operands scratch)
      (cfg4 (some 14) false false op code depth (escapeBits scratch.reverse ++ operands) []) := by
  induction scratch generalizing operands v p with
  | nil =>
      refine .cons (b := cfg4 (some 10) false false op code depth operands []) ?_ ?_
      · simp [step, execInstr, cfg4, triple, quadruple, readRegs]
      · refine .cons ?_ (.refl _)
        simp [step, execInstr, cfg4, triple, quadruple, escapeBits]
  | cons b bs ih =>
      have h := (literalService_encode_cycle b v p op code depth operands bs).trans
        (ih (true :: b :: operands) true true)
      have hn : 5 + (5 * bs.length + 2) = 5 * (b :: bs).length + 2 := by
        simp only [List.length_cons]
        omega
      simpa only [hn, List.reverse_cons, escapeBits_append, escapeBits,
        List.append_assoc, List.cons_append, List.nil_append] using h

theorem literalService_encode_trace (bits code depth operands : List Bool) (v p op : Bool) :
    Trace literalService (5 * bits.length + 7)
      (cfg4 (some 7) v p op code depth operands bits.reverse)
      (cfg4 none true false op code depth (true :: (Encoding.frame bits ++ operands)) []) := by
  have init : Trace literalService 2
      (cfg4 (some 7) v p op code depth operands bits.reverse)
      (cfg4 (some 9) false p op code depth (false :: operands) bits.reverse) := by
    refine .cons (b := cfg4 (some 8) false p op code depth operands bits.reverse) ?_ ?_
    · simp [step, execInstr, cfg4, triple, quadruple]
    · refine .cons ?_ (.refl _)
      simp [step, execInstr, cfg4, triple, quadruple]
  have loop := literalService_encode_loop bits.reverse code depth (false :: operands) false p op
  have finish : Trace literalService 3
      (cfg4 (some 14) false false op code depth (Encoding.frame bits ++ operands) [])
      (cfg4 none true false op code depth (true :: (Encoding.frame bits ++ operands)) []) := by
    refine .cons (b := cfg4 (some 15) true false op code depth (Encoding.frame bits ++ operands) []) ?_ ?_
    · simp [step, execInstr, cfg4, triple, quadruple]
    refine .cons (b := cfg4 (some 16) true false op code depth (true :: (Encoding.frame bits ++ operands)) []) ?_ ?_
    · simp [step, execInstr, cfg4, triple, quadruple]
    refine .cons ?_ (.refl _)
    simp [step, execInstr, cfg4, triple, quadruple]
  have loop' : Trace literalService (5 * bits.length + 2)
      (cfg4 (some 9) false p op code depth (false :: operands) bits.reverse)
      (cfg4 (some 14) false false op code depth (Encoding.frame bits ++ operands) []) := by
    simpa [List.length_reverse, List.reverse_reverse, frame_eq_escape,
      List.append_assoc] using loop
  have h := (init.trans loop').trans finish
  have hn : 2 + (5 * bits.length + 2) + 3 = 5 * bits.length + 7 := by omega
  simpa only [hn] using h

end SubexponentialSAT.SubexpPostfixControl

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SubexpNormalizeProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.size_forCmd _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_stack_self _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_one _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_three _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_two _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_zero _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_equivalent _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_reverse _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_stacks _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_strict _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.NegatedCoreProgram.unitCode_encodeNat _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.Filter.unread_false _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.SubexpTautologyProgram.oppositePresent_encodeNat _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Concrete syntax routines for CNF normalization

This module begins the machine implementation of normalization with the
complement-query operation used in tautology testing. `negateProgram` is one
fixed finite instruction table. It scans a unary literal code in pairs and
emits the code with its polarity flipped. Unbounded data stays on the stacks.

The theorems count actual `BitProgram.step` transitions. Full formula
deduplication, tautology filtering, and absorption are separate obligations;
this routine is not presented as the completed normalization algorithm.
-/

namespace SubexponentialSAT.SubexpNormalizeProgram

open BitProgram
open ParserProgram (cfg)

private theorem negate_start (v p : Bool) (input output : List Bool) :
    Trace negateProgram 2 (cfg (some 0) v p input output)
      (cfg (some 2) false p input (false :: output)) := by
  refine .cons (b := cfg (some 1) false p input output) ?_ (.cons ?_ (.refl _)) <;>
    simp [step, cfg, execInstr]

/-- Eight fixed instructions consume one pair of unary marks. -/
theorem negate_pair (v p : Bool) (input output : List Bool) :
    Trace negateProgram 8 (cfg (some 2) v p (true :: true :: input) output)
      (cfg (some 2) true true input (true :: true :: output)) := by
  refine .cons (b := cfg (some 3) true true (true :: input) output) ?_
    (.cons (b := cfg (some 4) true true (true :: input) output) ?_
    (.cons (b := cfg (some 5) true true (true :: input) output) ?_
    (.cons (b := cfg (some 6) true true input output) ?_
    (.cons (b := cfg (some 7) true true input output) ?_
    (.cons (b := cfg (some 8) true true input output) ?_
    (.cons (b := cfg (some 9) true true input (true :: output)) ?_
    (.cons ?_ (.refl _)))))))) <;>
    simp [step, cfg, execInstr, readRegs]

private theorem negate_finish (v p : Bool) (input output : List Bool) :
    Trace negateProgram 3 (cfg (some 12) v p input output)
      (cfg none false false input output) := by
  refine .cons (b := cfg (some 13) false p input output) ?_
    (.cons (b := cfg (some 14) false false input output) ?_
    (.cons ?_ (.refl _))) <;>
    simp [step, cfg, execInstr]

private theorem negate_even_zero (v p : Bool) (input output : List Bool) :
    Trace negateProgram 8 (cfg (some 2) v p (false :: input) output)
      (cfg none false false input (true :: output)) := by
  have h : Trace negateProgram 5 (cfg (some 2) v p (false :: input) output)
      (cfg (some 12) true true input (true :: output)) := by
    refine .cons (b := cfg (some 3) false true input output) ?_
      (.cons (b := cfg (some 4) false true input output) ?_
      (.cons (b := cfg (some 10) false true input output) ?_
      (.cons (b := cfg (some 11) true true input output) ?_
      (.cons ?_ (.refl _))))) <;>
      simp [step, cfg, execInstr, readRegs]
  exact h.trans (negate_finish true true input (true :: output))

private theorem negate_odd_zero (v p : Bool) (input output : List Bool) :
    Trace negateProgram 9 (cfg (some 2) v p (true :: false :: input) output)
      (cfg none false false input output) := by
  have h : Trace negateProgram 6 (cfg (some 2) v p (true :: false :: input) output)
      (cfg (some 12) false true input output) := by
    refine .cons (b := cfg (some 3) true true (false :: input) output) ?_
      (.cons (b := cfg (some 4) true true (false :: input) output) ?_
      (.cons (b := cfg (some 5) true true (false :: input) output) ?_
      (.cons (b := cfg (some 6) false true input output) ?_
      (.cons (b := cfg (some 7) false true input output) ?_
      (.cons ?_ (.refl _)))))) <;>
      simp [step, cfg, execInstr, readRegs]
  exact h.trans (negate_finish false true input output)

private theorem negate_even_loop (n : ℕ) (rest output : List Bool) (v p : Bool) :
    Trace negateProgram (8 * n + 8)
      (cfg (some 2) v p (Encoding.encodeNat (2 * n) ++ rest) output)
      (cfg none false false rest (List.replicate (2 * n + 1) true ++ output)) := by
  induction n generalizing output v p with
  | zero => simpa [Encoding.encodeNat] using negate_even_zero v p rest output
  | succ n ih =>
      have h := (negate_pair v p (Encoding.encodeNat (2 * n) ++ rest) output).trans
        (ih (true :: true :: output) true true)
      have htime : 8 + (8 * n + 8) = 8 * (n + 1) + 8 := by omega
      have hin : Encoding.encodeNat (2 * (n + 1)) ++ rest =
          true :: true :: (Encoding.encodeNat (2 * n) ++ rest) := by
        rw [show 2 * (n + 1) = 2 + 2 * n by omega]
        simp [Encoding.encodeNat, List.replicate_add, List.append_assoc]
      have hout : List.replicate (2 * n + 1) true ++ true :: true :: output =
          List.replicate (2 * (n + 1) + 1) true ++ output := by
        rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega]
        simp [List.replicate_add, List.append_assoc]
      simpa only [htime, hin, hout] using h

private theorem negate_odd_loop (n : ℕ) (rest output : List Bool) (v p : Bool) :
    Trace negateProgram (8 * n + 9)
      (cfg (some 2) v p (Encoding.encodeNat (2 * n + 1) ++ rest) output)
      (cfg none false false rest (List.replicate (2 * n) true ++ output)) := by
  induction n generalizing output v p with
  | zero => simpa [Encoding.encodeNat] using negate_odd_zero v p rest output
  | succ n ih =>
      have h := (negate_pair v p (Encoding.encodeNat (2 * n + 1) ++ rest) output).trans
        (ih (true :: true :: output) true true)
      have htime : 8 + (8 * n + 9) = 8 * (n + 1) + 9 := by omega
      have hin : Encoding.encodeNat (2 * (n + 1) + 1) ++ rest =
          true :: true :: (Encoding.encodeNat (2 * n + 1) ++ rest) := by
        rw [show 2 * (n + 1) + 1 = 2 + (2 * n + 1) by omega]
        simp [Encoding.encodeNat, List.replicate_add, List.append_assoc]
      have hout : List.replicate (2 * n) true ++ true :: true :: output =
          List.replicate (2 * (n + 1)) true ++ output := by
        rw [show 2 * (n + 1) = 2 * n + 2 by omega]
        simp [List.replicate_add, List.append_assoc]
      simpa only [htime, hin, hout] using h

/-- Actual execution on a valid encoded literal. The input suffix and output
accumulator are preserved exactly, so this is usable as a linked subroutine. -/
theorem negate_trace (c : ℕ) (rest output : List Bool) (v p : Bool) :
    Trace negateProgram (negateSteps c)
      (cfg (some 0) v p (Encoding.encodeNat c ++ rest) output)
      (cfg none false false rest
        (Encoding.encodeNat (SubexpFrontend.negateCode c) ++ output)) := by
  have hmod : c % 2 = 0 ∨ c % 2 = 1 := by omega
  rcases hmod with hmod | hmod
  · have hc : c = 2 * (c / 2) := by omega
    have hloop := negate_even_loop (c / 2) rest (false :: output) false p
    rw [← show Encoding.encodeNat c = Encoding.encodeNat (2 * (c / 2)) from
      congrArg Encoding.encodeNat hc] at hloop
    have h := (negate_start v p (Encoding.encodeNat c ++ rest) output).trans
      hloop
    have htime : 2 + (8 * (c / 2) + 8) = 8 * (c / 2) + 10 := by omega
    rw [htime] at h
    simpa [negateSteps, SubexpFrontend.negateCode, hmod, Encoding.encodeNat,
      List.append_assoc, Nat.add_assoc] using h
  · have hc : c = 2 * (c / 2) + 1 := by omega
    have hloop := negate_odd_loop (c / 2) rest (false :: output) false p
    rw [← show Encoding.encodeNat c = Encoding.encodeNat (2 * (c / 2) + 1) from
      congrArg Encoding.encodeNat hc] at hloop
    have h := (negate_start v p (Encoding.encodeNat c ++ rest) output).trans
      hloop
    have htime : 2 + (8 * (c / 2) + 9) = 8 * (c / 2) + 11 := by omega
    rw [htime] at h
    simpa [negateSteps, SubexpFrontend.negateCode, hmod, Encoding.encodeNat,
      List.append_assoc, Nat.add_assoc] using h

theorem negateSteps_le (c : ℕ) : negateSteps c ≤ 4 * c + 10 := by
  unfold negateSteps
  omega

/-! ## Actual record-filter output step

The predicate's result occupies register 2. The following fixed callback
consumes the reversed record on stack 3, prepends its framed representation to
stack 2 exactly when selected, and resets the iterator's flags. Its two other
stacks are preserved. Computing the selection bit is a separate operation.
-/

theorem emitRecord_trace (bits source work output : List Bool) (v p selected : Bool) :
    Trace emitRecordProgram (5 * bits.length + 7)
      ((filterState v p selected source work output bits.reverse).withPC
        (some emitRecordProgram.entry))
      ((filterState true false selected source work
        (true :: (Encoding.frame bits ++ output)) []).withPC none) := by
  have hstep : step emitRecordProgram = step SubexpPostfixControl.literalService := by
    funext c
    rfl
  change SubexponentialSAT.Computation.Trace (step emitRecordProgram) _ _ _
  rw [hstep]
  simpa only [emitRecordProgram, step, filterState, StructuredProgram.State.withPC,
    SubexpPostfixControl.cfg4] using
      SubexpPostfixControl.literalService_encode_trace bits source work output v p selected

theorem discardRecord_trace (bits source work output : List Bool) (v p selected : Bool) :
    Trace discardRecordProgram (2 * bits.length + 3)
      ((filterState v p selected source work output bits.reverse).withPC
        (some discardRecordProgram.entry))
      ((filterState false false selected source work output []).withPC none) := by
  have h := StackRoutines.clearProgram_trace (r := 3) (s := 4) 3 0 1
    (SubexpPostfixControl.triple v p selected)
    (SubexpPostfixControl.quadruple source work output bits.reverse)
  have hh := StackRoutines.halt_after_trace (StackRoutines.clearProgram (3 : Fin 4)
    (0 : Fin 3) 1) h 2 rfl rfl
  simpa [discardRecordProgram, StackRoutines.clearProgram, StackRoutines.clearResult,
    StackRoutines.clearStacks, filterState, StructuredProgram.State.withPC,
    readRegs, Nat.add_assoc] using hh

theorem resetFilterFlags_eval (v p selected : Bool)
    (source work output payload : List Bool) :
    StructuredProgram.Eval resetFilterFlags 3
      (filterState v p selected source work output payload)
      (filterState false true false source work output payload) := by
  have h0 : StructuredProgram.Eval (.atom (.set 0 false)) 1
      (filterState v p selected source work output payload)
      (filterState false p selected source work output payload) := by
    simpa [StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.withPC, StructuredProgram.State.ofCfg, execInstr,
      filterState] using StructuredProgram.Eval.atom (.set 0 false)
        (filterState v p selected source work output payload)
  have h1 : StructuredProgram.Eval (.atom (.set 1 true)) 1
      (filterState false p selected source work output payload)
      (filterState false true selected source work output payload) := by
    simpa [StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.withPC, StructuredProgram.State.ofCfg, execInstr,
      filterState] using StructuredProgram.Eval.atom (.set 1 true)
        (filterState false p selected source work output payload)
  have h2 : StructuredProgram.Eval (.atom (.set 2 false)) 1
      (filterState false true selected source work output payload)
      (filterState false true false source work output payload) := by
    simpa [StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.withPC, StructuredProgram.State.ofCfg, execInstr,
      filterState] using StructuredProgram.Eval.atom (.set 2 false)
        (filterState false true selected source work output payload)
  exact .seq h0 (.seq h1 h2)

/-- An actual measured branch: the kept record is encoded, and an omitted
record is consumed. Both paths leave the callback ready for the next record. -/
theorem emitIfSelected_eval (selected : Bool)
    (bits source work output : List Bool) (v p : Bool) :
    StructuredCalls.Eval emitIfSelected (emitIfSelectedSteps selected bits)
      (filterState v p selected source work output bits.reverse)
      (filterState false true false source work
        (if selected then true :: (Encoding.frame bits ++ output) else output) []) := by
  cases selected with
  | false =>
      have hc := StructuredCalls.Eval.call discardRecordProgram
        (discardRecord_trace bits source work output v p false)
      have hi := StructuredCalls.Eval.ite_false (yes := .call emitRecordProgram)
        (test := (2 : Fin 3)) (by rfl) hc
      have hs := hi.seq (StructuredCalls.Eval.base
        (resetFilterFlags_eval false false false source work output []))
      simpa [emitIfSelected, emitIfSelectedSteps, Nat.add_assoc] using hs
  | true =>
      have hc := StructuredCalls.Eval.call emitRecordProgram
        (emitRecord_trace bits source work output v p true)
      have hi := StructuredCalls.Eval.ite_true (no := .call discardRecordProgram)
        (test := (2 : Fin 3)) (by rfl) hc
      have hs := hi.seq (StructuredCalls.Eval.base
        (resetFilterFlags_eval true false true source work
          (true :: (Encoding.frame bits ++ output)) []))
      simpa [emitIfSelected, emitIfSelectedSteps, Nat.add_assoc] using hs

theorem emitIfSelected_trace (selected : Bool)
    (bits source work output : List Bool) (v p : Bool) :
    Trace emitIfSelectedProgram (emitIfSelectedSteps selected bits + 1)
      ((filterState v p selected source work output bits.reverse).withPC
        (some emitIfSelectedProgram.entry))
      ((filterState false true false source work
        (if selected then true :: (Encoding.frame bits ++ output) else output) []).withPC none) :=
  StructuredCalls.compiled_halt_trace
    (emitIfSelected_eval selected bits source work output v p) 3 2

theorem emitIfSelected_steps_le (selected : Bool) (bits : List Bool) :
    emitIfSelectedSteps selected bits + 1 ≤ 5 * bits.length + 12 := by
  unfold emitIfSelectedSteps
  split <;> omega

/-! ## A complete record-order reversal pass

Prepending accepted records reverses their order. This second, unconditional
pass restores the order required by `List.filter` and the executable
sparsifier. It reverses the records, never the bits within a record.
-/

theorem recordState_eq (base : StructuredProgram.State 3 4)
    (v p f : Bool) (source payload : List Bool) :
    RecordPrograms.state filterPorts base v p f source payload =
      filterState v p f source (base.stacks 1) (base.stacks 2) payload := by
  apply congrArg₂ StructuredProgram.State.mk
  · funext i
    fin_cases i <;> simp [ filterPorts,
      SubexpPostfixControl.triple]
  · funext i
    fin_cases i <;> simp [ filterPorts,
      SubexpPostfixControl.quadruple]

theorem emitEveryRecord_eval (bits source work output : List Bool) (v p f : Bool) :
    StructuredCalls.Eval emitEveryRecord (5 * bits.length + 12)
      (filterState v p f source work output bits.reverse)
      (filterState false true false source work
        (true :: (Encoding.frame bits ++ output)) []) := by
  have hset : StructuredProgram.Eval (.atom (.set 2 true)) 1
      (filterState v p f source work output bits.reverse)
      (filterState v p true source work output bits.reverse) := by
    simpa [StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.withPC, StructuredProgram.State.ofCfg, execInstr,
      filterState] using StructuredProgram.Eval.atom (.set 2 true)
        (filterState v p f source work output bits.reverse)
  have h := (StructuredCalls.Eval.base hset).seq
    (emitIfSelected_eval true bits source work output v p)
  have ht : 1 + emitIfSelectedSteps true bits = 5 * bits.length + 12 := by
    simp only [emitIfSelectedSteps, ite_true, if_true]
    omega
  simpa only [ht, emitEveryRecord, Bool.true_eq, ite_true, if_true] using h

theorem emitEveryRecord_contract :
    RecordPrograms.CallbackContractWith filterPorts emitEveryRecord
      (fun _ => false) (fun bits => 5 * bits.length + 12) (fun _ => True) PrependEffect := by
  intro bits tail base _
  let next : StructuredProgram.State 3 4 :=
    { base with «stacks» :=
        Function.update base.stacks 2 (true :: (Encoding.frame bits ++ base.stacks 2)) }
  refine ⟨5 * bits.length + 12, next, le_rfl, trivial, ?_, ?_⟩
  · simp [PrependEffect, next]
  · rw [recordState_eq, recordState_eq]
    simpa [next] using
      emitEveryRecord_eval bits tail (base.stacks 1) (base.stacks 2) false true false

theorem prependVisits_result {records : List (List Bool)}
    {before after : StructuredProgram.State 3 4}
    (h : RecordPrograms.Visits (fun _ => false) PrependEffect records before after)
    (acc : List (List Bool)) (hacc : before.stacks 2 = Encoding.encodeList id acc) :
    after.stacks 2 = Encoding.encodeList id (records.reverse ++ acc) ∧
      after.stacks 1 = before.stacks 1 := by
  induction h generalizing acc with
  | nil base => simpa using And.intro hacc (Eq.refl (base.stacks 1))
  | hit ht _ => cases ht
  | @miss bits records before middle after _ he _ ih =>
      have hm : middle.stacks 2 = Encoding.encodeList id (bits :: acc) := by
        rw [he.2, hacc]
        rfl
      obtain ⟨hout, hwork⟩ := ih (bits :: acc) hm
      refine ⟨?_, hwork.trans he.1⟩
      simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using hout

theorem reverseRecords_eval (records acc : List (List Bool))
    (suffix work : List Bool) (v p f : Bool) :
    ∃ n, n ≤ 3 + RecordPrograms.budget (fun bits => 5 * bits.length + 12) records ∧
      StructuredCalls.Eval reverseRecordsCmd n
        (filterState v p f (Encoding.encodeList id records ++ suffix) work
          (Encoding.encodeList id acc) [])
        (filterState false true false suffix work
          (Encoding.encodeList id (records.reverse ++ acc)) []) := by
  let base := filterState false true false [] work (Encoding.encodeList id acc) []
  obtain ⟨n, next, hn, _, hhistory, hrun⟩ :=
    RecordPrograms.iterate_run_with filterPorts emitEveryRecord
      (fun _ => false) (fun bits => 5 * bits.length + 12) (fun _ => True) PrependEffect
      emitEveryRecord_contract records suffix base trivial v p f
  obtain ⟨hout, hwork⟩ := prependVisits_result hhistory acc rfl
  rw [recordState_eq, recordState_eq, hout, hwork] at hrun
  have hany : records.any (fun _ => false) = false := by
    induction records <;> simp_all
  refine ⟨n, hn, ?_⟩
  simpa [reverseRecordsCmd, base, filterState, hany] using hrun

theorem reverseRecords_budget (records : List (List Bool)) :
    RecordPrograms.budget (fun bits => 5 * bits.length + 12) records =
      11 * (records.map List.length).sum + 19 * records.length := by
  induction records with
  | nil => rfl
  | cons bits records ih =>
      simp only [RecordPrograms.budget, ih, List.map_cons, List.sum_cons, List.length_cons]
      omega

/-- The entire record reversal pass takes linearly many actual instructions.
It preserves a trailing input suffix and the separate work stack. -/
theorem reverseRecords_runsIn (records acc : List (List Bool))
    (suffix work : List Bool) (v p f : Bool) :
    RunsIn reverseRecordsProgram (10 * (Encoding.encodeList id records).length)
      ((filterState v p f (Encoding.encodeList id records ++ suffix) work
        (Encoding.encodeList id acc) []).withPC (some reverseRecordsProgram.entry))
      ((filterState false true false suffix work
        (Encoding.encodeList id (records.reverse ++ acc)) []).withPC none) := by
  obtain ⟨n, hn, hrun⟩ := reverseRecords_eval records acc suffix work v p f
  refine ⟨n + 1, ?_, StructuredCalls.compiled_halt_trace hrun 0 2⟩
  rw [reverseRecords_budget] at hn
  have hlength := ProgramEncoding.encodeRecords_length records
  change (Encoding.encodeList id records).length = _ at hlength
  omega

/-! ## Exact-order contract for the full normalization filter

The selection callback in the following theorem is a fixed structured
program with measured executions. No procedure is manufactured from the
mathematical predicate. Once that callback is supplied, the theorem tracks
the output of the actual generic record iterator, including record order.
-/

theorem filterVisits_result {r s : ℕ} (output : Fin s) (keep : List Bool → Bool)
    {records : List (List Bool)} {before after : StructuredProgram.State r s}
    (h : RecordPrograms.Visits (fun _ => false) (FilterEffect output keep)
      records before after)
    (acc : List (List Bool)) (hacc : before.stacks output = Encoding.encodeList id acc) :
    after.stacks output = Encoding.encodeList id ((records.filter keep).reverse ++ acc) := by
  induction h generalizing acc with
  | nil base => simpa using hacc
  | hit ht _ => cases ht
  | @miss bits records before middle after _ he _ ih =>
      cases hkeep : keep bits with
      | false =>
          have hm : middle.stacks output = Encoding.encodeList id acc := by
            simpa [FilterEffect, hkeep, hacc] using he
          simpa [List.filter_cons, hkeep] using ih acc hm
      | true =>
          have hm : middle.stacks output = Encoding.encodeList id (bits :: acc) := by
            simpa [FilterEffect, hkeep, hacc, Encoding.encodeList] using he
          simpa [List.filter_cons, hkeep, List.reverse_cons, List.append_assoc] using
            ih (bits :: acc) hm

/-- A correctness interface for normalization's actual filter callback. The
conclusion tracks `reverse (List.filter keep records)` exactly. Applying
`reverseRecordsProgram` afterward restores `List.filter` order. -/
theorem filter_iterate_run {r s : ℕ} (ports : RecordPrograms.Ports r s)
    (callback : StructuredCalls.Cmd r s) (keep : List Bool → Bool)
    (cost : List Bool → ℕ) (invariant : StructuredProgram.State r s → Prop)
    (output : Fin s)
    (hsource : output ≠ ports.source) (hpayload : output ≠ ports.payload)
    (contract : RecordPrograms.CallbackContractWith ports callback
      (fun _ => false) cost invariant (FilterEffect output keep))
    (records acc : List (List Bool)) (suffix : List Bool)
    (base : StructuredProgram.State r s) (hbase : invariant base)
    (hacc : base.stacks output = Encoding.encodeList id acc) (v p f : Bool) :
    ∃ (n : ℕ) (next : StructuredProgram.State r s),
      n ≤ 3 + RecordPrograms.budget cost records ∧ invariant next ∧
      (RecordPrograms.state ports next false true false suffix []).stacks output =
        Encoding.encodeList id ((records.filter keep).reverse ++ acc) ∧
      StructuredCalls.Eval (RecordPrograms.iterate ports callback) n
        (RecordPrograms.state ports base v p f (Encoding.encodeList id records ++ suffix) [])
        (RecordPrograms.state ports next false true false suffix []) := by
  obtain ⟨n, next, hn, hnext, hhistory, hrun⟩ :=
    RecordPrograms.iterate_run_with ports callback (fun _ => false) cost invariant
      (FilterEffect output keep) contract records suffix base hbase v p f
  have hout := filterVisits_result output keep hhistory acc hacc
  have hany : records.any (fun _ => false) = false := by
    induction records <;> simp_all
  have hfinal := (RecordPrograms.state_stack_frame ports next false true false
    suffix [] output hsource hpayload).trans hout
  exact ⟨n, next, hn, hnext, hfinal, by simpa [hany] using hrun⟩

end SubexponentialSAT.SubexpNormalizeProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecClauseFilterReverse
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_stack_self _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_one _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_three _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_two _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_zero _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_equivalent _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_reverse _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_stacks _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_strict _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-! Shared actual record reversal for the clause-filter storage layout. -/

namespace SubexponentialSAT.ExecClauseFilterReverse

open BitProgram StructuredCalls

theorem flags_self (regs : Regs) : flags regs (regs 0) (regs 1) (regs 14) = regs := by
  funext i
  by_cases h0 : i = 0 <;> by_cases h1 : i = 1 <;> by_cases h14 : i = 14 <;>
    simp_all [flags ]

theorem regPort_injective : Function.Injective regPort := by decide
theorem stackPort_injective : Function.Injective stackPort := by decide

private theorem embed_reverse (regs : Regs) (value present found : Bool)
    (source0 output0 payload0 source output payload : List Bool) :
    embedState regPort stackPort (state regs source0 output0 payload0)
      (SubexpNormalizeProgram.filterState value present found source [] output payload) =
      state (flags regs value present found) output source payload := by
  apply embedState_eq_of_ports regPort stackPort _ _ _ regPort_injective stackPort_injective
  · intro i
    fin_cases i <;> simp [regPort, flags, state, SubexpNormalizeProgram.filterState,
      SubexpPostfixControl.triple]
  · intro i hi
    have h0 : i ≠ 0 := fun h => hi ⟨0, h.symm⟩
    have h1 : i ≠ 1 := fun h => hi ⟨1, h.symm⟩
    have h14 : i ≠ 14 := fun h => hi ⟨2, h.symm⟩
    simp [state, flags, h0, h1, h14]
  · intro i
    fin_cases i <;> rfl
  · intro i hi
    have h14 : i ≠ 14 := fun h => hi ⟨0, h.symm⟩
    have h9 : i ≠ 9 := fun h => hi ⟨1, h.symm⟩
    have h13 : i ≠ 13 := fun h => hi ⟨2, h.symm⟩
    have h15 : i ≠ 15 := fun h => hi ⟨3, h.symm⟩
    fin_cases i <;> simp_all [state]

/-- Reverse whole records from stack 14 onto the encoded accumulator in
stack 13. All thirteen work stacks and payload stack 15 finish empty. -/
theorem reverse_eval (records acc : List (List Bool)) (regs : Regs) :
    ∃ n ≤ 10 * (Encoding.encodeList id records).length,
      Eval command n
        (state regs (Encoding.encodeList id acc) (Encoding.encodeList id records) [])
        (state (flags regs false true false)
          (Encoding.encodeList id (records.reverse ++ acc)) [] []) := by
  obtain ⟨n, hn, ht⟩ := SubexpNormalizeProgram.reverseRecords_runsIn records acc [] []
    (regs 0) (regs 1) (regs 14)
  simp only [List.append_nil] at ht
  have he := eval_call_lifted SubexpNormalizeProgram.reverseRecordsProgram regPort stackPort
    (state regs (Encoding.encodeList id acc) (Encoding.encodeList id records) [])
    regPort_injective stackPort_injective ht
  refine ⟨n, hn, ?_⟩
  simpa only [embed_reverse, flags_self, command, program] using he

end SubexponentialSAT.ExecClauseFilterReverse

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecCNFSemanticHelpers
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.cleanLiterals_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.contains_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.dedupClauses_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.dedupLiterals_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.equivalent_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.strictSubset_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.subset_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.tautology_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.formulaList_length _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.choiceOfSelected_core _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.choiceOfSelected_petals _root_.OAI.Algorithms.SubexponentialSAT.ExecSunflowerSearch.check_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecSunflowerSearch.clauseSet_difference _root_.OAI.Algorithms.SubexponentialSAT.ExecSunflowerSearch.clauseSet_intersection _root_.OAI.Algorithms.SubexponentialSAT.ExecSunflowerSearch.core_nonempty_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecSunflowerSearch.dedupClauses_length _root_.OAI.Algorithms.SubexponentialSAT.ExecSunflowerSearch.dedupLiterals_length _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-! Exact list identities used when composing executable CNF filters. -/
namespace SubexponentialSAT.Encoding
universe u

/-- Filtering discards complete frames; this bound needs no property of the
payload encoder. -/
theorem length_encodeList_filter_le {α : Type u} (enc : α → List Bool)
    (keep : α → Bool) (values : List α) :
    (encodeList enc (values.filter keep)).length ≤ (encodeList enc values).length := by
  induction values with
  | nil => simp
  | cons a values ih =>
    cases h : keep a with
    | false =>
      simp [ h, length_encodeList_cons] ; omega
    | true =>
      simp [ h, length_encodeList_cons] ; omega

end SubexponentialSAT.Encoding

namespace SubexponentialSAT.ExecCNF
universe u
variable {α : Type u} [DecidableEq α]

theorem any_strictSubset_dedupClauses (F : Formula α) (C : Clause α) :
    (dedupClauses F).any (fun D => strictSubset D C) =
      F.any (fun D => strictSubset D C) := by
  apply Bool.eq_iff_iff.mpr
  simp only [any_strictSubset_true, formulaSet_dedupClauses]

/-- An implementation may first remove duplicate clauses, then use that same
list as the scan master, without changing the exact ordered output of absorb. -/
theorem absorb_eq_filter_dedup (F : Formula α) :
    absorb F = (dedupClauses F).filter
      (fun C => !((dedupClauses F).any (fun D => strictSubset D C))) := by
  simp only [absorb, any_strictSubset_dedupClauses]

/-- Clause deduplication retains a subsequence of the original payloads. -/
theorem length_encodeList_dedupClauses_le (enc : Clause α → List Bool) (F : Formula α) :
    (Encoding.encodeList enc (dedupClauses F)).length ≤
      (Encoding.encodeList enc F).length := by
  induction F with
  | nil => rfl
  | cons C F ih =>
    by_cases h : F.any (fun D => equivalent C D) = true
    · simp [dedupClauses, h, Encoding.length_encodeList_cons] ; omega
    · simp [dedupClauses, h, Encoding.length_encodeList_cons] ; omega

/-- Absorption cannot increase the serialized formula length, even when the
payload encoder uses unequal-length clause encodings. -/
theorem length_encodeList_absorb_le (enc : Clause α → List Bool) (F : Formula α) :
    (Encoding.encodeList enc (absorb F)).length ≤
      (Encoding.encodeList enc F).length := by
  unfold absorb
  exact (Encoding.length_encodeList_filter_le enc _ _).trans
    (length_encodeList_dedupClauses_le enc F)

end SubexponentialSAT.ExecCNF

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ListRegisterProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.addService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.doneExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.errorExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.mulService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushService_halt _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code0 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code1 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code2 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code3 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code4 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Unbounded Boolean-list registers implemented by finite programs

Logical words are Boolean stacks.  Three fixed scratch stacks suffice for
alias-safe word assignment, prefixing, and appending; all are restored empty.
The programs below contain only the existing finite Boolean/stack instructions.
Every stated cost is proved by an actual execution trace.
-/

namespace SubexponentialSAT.ListRegisterProgram

open BitProgram StackRoutines ProgramLinking

theorem clear_run {r s : ℕ} (src : Fin s) (value present : Fin r)
    (regs : Fin r → Bool) (stk : Stacks (Fin s)) :
    Run (clearProgram src value present) (2 * (stk src).length + 3)
      regs stk (readRegs regs value present none) (clearStacks src stk) := by
  have h := halt_after_trace _ (clearProgram_trace src value present regs stk) 2 rfl rfl
  simpa [Run, clearProgram, clearResult, Nat.add_assoc] using h

theorem transfer_run {r s : ℕ} (src dst : Fin s) (value present : Fin r)
    (hsd : src ≠ dst) (hvp : value ≠ present)
    (regs : Fin r → Bool) (stk : Stacks (Fin s)) :
    Run (transferProgram src dst value present) (3 * (stk src).length + 3)
      regs stk (readRegs regs value present none) (transferStacks src dst stk) := by
  have h := halt_after_trace _ (transferProgram_trace src dst value present hsd hvp regs stk)
    3 rfl rfl
  simpa [Run, transferProgram, transferResult, Nat.add_assoc] using h

theorem copy_run {r s : ℕ} (src dst tmp : Fin s) (value present : Fin r)
    (hsd : src ≠ dst) (hst : src ≠ tmp) (htd : tmp ≠ dst) (hvp : value ≠ present)
    (regs : Fin r → Bool) (stk : Stacks (Fin s)) (htmp : stk tmp = []) :
    Run (copyProgram src dst tmp value present) (7 * (stk src).length + 5)
      regs stk (readRegs regs value present none) (copyStacks src dst stk) := by
  have h := halt_after_trace _ (copyProgram_trace src dst tmp value present
    hsd hst htd hvp regs stk htmp) 7 rfl rfl
  simpa [Run, copyProgram, copyResult, Nat.add_assoc] using h

end SubexponentialSAT.ListRegisterProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecClauseFiltersProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.size_forCmd _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecPetalFamilyProgram.mapPayload_encodeClause _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.Filter.unread_false _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Exact-order clause filters on encoded formulas

The relation scanner occupies stacks 0--12. The outer record pass uses stack
13 for unread records, stack 14 for the reversed output record list, and stack
15 for the reversed current payload. Two stack transfers put a clause into the
scanner and return it to the existing frame emitter.
-/


namespace SubexponentialSAT.ExecClauseFiltersProgram

open BitProgram StructuredCalls
open ExecClauseRelationScan (Clause Formula Mode encodeClause encodeFormula test)

theorem scanStack_injective : Function.Injective scanStack := Fin.castAdd_injective 13 3

private theorem embed_smallState (frameRegs regs : Regs)
    (query0 answer0 master0 query answer master source output payload : List Bool) :
    embedState id scanStack (state frameRegs query0 answer0 master0 source output payload)
      (smallState regs query answer master) = state regs query answer master source output payload := by
  apply embedState_eq_of_ports id scanStack _ _ _ Function.injective_id scanStack_injective
  · intro i; rfl
  · intro i hi; exact (hi ⟨i, rfl⟩).elim
  · intro i; fin_cases i <;> rfl
  · intro i hi
    have hlo : 13 ≤ i.val := by
      by_contra h
      have hil : i.val < 13 := by omega
      exact hi ⟨⟨i.val, hil⟩, Fin.ext rfl⟩
    fin_cases i <;> simp_all [state]

theorem scan_eval (mode : Mode) (F : Formula) (Q : Clause) (regs : Regs)
    (source output : List Bool) :
    ∃ (n : ℕ) (rf : Regs), n ≤ ExecClauseRelationScan.Preserving.bound F Q ∧
      rf 14 = F.any (fun C => test mode C Q) ∧
      Eval (scan mode) n
        (state regs (encodeClause Q) [] (encodeFormula F) source output [])
        (state rf (encodeClause Q) [F.any (fun C => test mode C Q)]
          (encodeFormula F) source output []) := by
  let start := smallState regs (encodeClause Q) [] (encodeFormula F)
  have hv : ExecClauseRelationScan.Preserving.invariant F Q start := by
    refine ⟨rfl, ⟨rfl, ?_⟩, rfl⟩
    intro i
    fin_cases i <;> rfl
  obtain ⟨e, ⟨n, hn, htrace⟩, he, hr, ho⟩ :=
    ExecClauseRelationScan.Preserving.program_runsIn mode F Q start hv rfl
  have heq : e = smallState e.regs (encodeClause Q)
      [F.any (fun C => test mode C Q)] (encodeFormula F) := by
    have hs : e.stacks = (smallState e.regs (encodeClause Q)
        [F.any (fun C => test mode C Q)] (encodeFormula F)).stacks := by
      funext i
      fin_cases i
      · exact he.2.1.2 0
      · exact he.2.1.2 1
      · exact he.2.1.2 2
      · exact he.2.1.2 3
      · exact he.2.1.2 4
      · exact he.2.1.2 5
      · exact he.2.1.2 6
      · exact he.2.1.2 7
      · exact he.2.1.2 8
      · exact he.2.1.1
      · exact he.2.2
      · exact ho
      · exact he.1
    cases e
    cases hs
    rfl
  have hcall := eval_call_lifted (ExecClauseRelationScan.Preserving.program mode)
    id scanStack (state regs (encodeClause Q) [] (encodeFormula F) source output [])
    Function.injective_id scanStack_injective htrace
  rw [heq] at hcall
  change Eval (scan mode) n
    (embedState id scanStack _ (smallState regs (encodeClause Q) [] (encodeFormula F))) _ at hcall
  rw [embed_smallState, embed_smallState] at hcall
  exact ⟨n, e.regs, hn, hr, hcall⟩

theorem transfer_eval (source target : Fin 16) (d : Data) (hne : source ≠ target) :
    Eval (transfer source target) (3 * (d.stacks source).length + 3)
      d (transferred source target d) :=
  .call _ (ListRegisterProgram.transfer_run source target 0 1 hne (by decide) d.regs d.stacks)

theorem clear_eval (port : Fin 16) (d : Data) :
    Eval (clear port) (2 * (d.stacks port).length + 3) d (cleared port d) :=
  .call _ (ListRegisterProgram.clear_run port 0 1 d.regs d.stacks)

theorem transfer_into_query (regs : Regs) (bits master source output : List Bool) :
    Eval (transfer 15 9) (3 * bits.length + 3)
      (state regs [] [] master source output bits.reverse)
      (state (reset regs) bits [] master source output []) := by
  have heq : transferred 15 9 (state regs [] [] master source output bits.reverse) =
      state (reset regs) bits [] master source output [] := by
    apply congrArg₂ StructuredProgram.State.mk rfl
    funext i
    fin_cases i <;> simp [ state, StackRoutines.transferStacks]
  have h := transfer_eval 15 9 (state regs [] [] master source output bits.reverse) (by decide)
  rw [heq] at h
  simpa [state] using h

theorem transfer_from_query (regs : Regs) (bits master source output : List Bool) :
    Eval (transfer 9 15) (3 * bits.length + 3)
      (state regs bits [] master source output [])
      (state (reset regs) [] [] master source output bits.reverse) := by
  have heq : transferred 9 15 (state regs bits [] master source output []) =
      state (reset regs) [] [] master source output bits.reverse := by
    apply congrArg₂ StructuredProgram.State.mk rfl
    funext i
    fin_cases i <;> simp [ state, StackRoutines.transferStacks]
  have h := transfer_eval 9 15 (state regs bits [] master source output []) (by decide)
  rw [heq] at h
  simpa [state] using h

theorem clear_answer (regs : Regs) (answer : Bool) (query master source output : List Bool) :
    Eval (clear 11) 5
      (state regs query [answer] master source output [])
      (state (reset regs) query [] master source output []) := by
  have heq : cleared 11 (state regs query [answer] master source output []) =
      state (reset regs) query [] master source output [] := by
    apply congrArg₂ StructuredProgram.State.mk rfl
    funext i
    fin_cases i <;> simp [ state, StackRoutines.clearStacks]
  have h := clear_eval 11 (state regs query [answer] master source output [])
  rw [heq] at h
  simpa [state] using h

theorem emitRegs_injective : Function.Injective emitRegs := by decide
theorem emitStacks_injective : Function.Injective emitStacks := by decide

private theorem embed_emit (regs : Regs) (value present selected : Bool)
    (query0 source0 output0 payload0 query source output payload answer master : List Bool) :
    embedState emitRegs emitStacks (state regs query0 answer master source0 output0 payload0)
      (SubexpNormalizeProgram.filterState value present selected source query output payload) =
      state (flags regs value present selected) query answer master source output payload := by
  apply embedState_eq_of_ports emitRegs emitStacks _ _ _ emitRegs_injective emitStacks_injective
  · intro i
    fin_cases i <;> simp [emitRegs, flags, state, SubexpNormalizeProgram.filterState,
      SubexpPostfixControl.triple]
  · intro i hi
    have h0 : i ≠ 0 := fun h => hi ⟨0, h.symm⟩
    have h1 : i ≠ 1 := fun h => hi ⟨1, h.symm⟩
    have h14 : i ≠ 14 := fun h => hi ⟨2, h.symm⟩
    simp [state, flags, h0, h1, h14]
  · intro i
    fin_cases i <;> rfl
  · intro i hi
    have h13 : i ≠ 13 := fun h => hi ⟨0, h.symm⟩
    have h9 : i ≠ 9 := fun h => hi ⟨1, h.symm⟩
    have h14 : i ≠ 14 := fun h => hi ⟨2, h.symm⟩
    have h15 : i ≠ 15 := fun h => hi ⟨3, h.symm⟩
    fin_cases i <;> simp_all [state]

theorem emit_eval (regs : Regs) (bits master source output : List Bool) :
    Eval emit (SubexpNormalizeProgram.emitIfSelectedSteps (regs 14) bits + 1)
      (state regs [] [] master source output bits.reverse)
      (state (flags regs false true false) [] [] master source
        (if regs 14 then true :: (Encoding.frame bits ++ output) else output) []) := by
  have h := eval_call_lifted SubexpNormalizeProgram.emitIfSelectedProgram emitRegs emitStacks
    (state regs [] [] master source output bits.reverse) emitRegs_injective emitStacks_injective
    (SubexpNormalizeProgram.emitIfSelected_trace (regs 14) bits source [] output (regs 0) (regs 1))
  simpa only [embed_emit, flags_self, emit] using h

/-- A complete encoded clause-selection callback, including the actual
relation scan, result cleanup, and framed output emission. -/
theorem callback_eval (mode : Mode) (F : Formula) (Q : Clause) (regs : Regs)
    (source output : List Bool) :
    ∃ (n : ℕ) (rf : Regs), n ≤ callbackBound F Q ∧
      rf 0 = false ∧ rf 1 = true ∧ rf 14 = false ∧
      Eval (callback mode) n
        (state regs [] [] (encodeFormula F) source output (encodeClause Q).reverse)
        (state rf [] [] (encodeFormula F) source
          (if !(F.any (fun C => test mode C Q)) then
            true :: (Encoding.frame (encodeClause Q) ++ output) else output) []) := by
  obtain ⟨n, scanned, hn, hflag, hscan⟩ :=
    scan_eval mode F Q (reset regs) source output
  let restored := reset (reset scanned)
  let flipped := Function.update restored 14 (!(restored 14))
  have hflip : Eval (.base (.atom (.bnot 14 14))) 1
      (state restored [] [] (encodeFormula F) source output (encodeClause Q).reverse)
      (state flipped [] [] (encodeFormula F) source output (encodeClause Q).reverse) := by
    exact .base (.atom _ _)
  have hselected : flipped 14 = !(F.any (fun C => test mode C Q)) := by
    simp [flipped, restored, reset, readRegs, hflag]
  have hemit := emit_eval flipped (encodeClause Q) (encodeFormula F) source output
  rw [hselected] at hemit
  have hfull := (transfer_into_query regs (encodeClause Q) (encodeFormula F) source output).seq
    (hscan.seq ((clear_answer scanned (F.any (fun C => test mode C Q))
      (encodeClause Q) (encodeFormula F) source output).seq
      ((transfer_from_query (reset scanned) (encodeClause Q) (encodeFormula F) source output).seq
        (hflip.seq hemit))))
  refine ⟨_, flags flipped false true false, ?_, ?_, ?_, ?_, hfull⟩
  · have hcost := SubexpNormalizeProgram.emitIfSelected_steps_le
      (!(F.any (fun C => test mode C Q))) (encodeClause Q)
    unfold callbackBound
    omega
  · simp [flags]
  · simp [flags]
  · simp [flags]

theorem record_state (regs : Regs) (query answer master source output payload tail bits : List Bool)
    (v p f : Bool) :
    RecordPrograms.state ports (state regs query answer master source output payload)
      v p f tail bits = state (flags regs v p f) query answer master tail output bits := by
  apply congrArg₂ StructuredProgram.State.mk rfl
  funext i
  fin_cases i <;> simp [ ports, state]

theorem state_invariant (F : Formula) (regs : Regs) (source output payload : List Bool) :
    invariant F (state regs [] [] (encodeFormula F) source output payload) :=
  ⟨regs, source, output, payload, rfl⟩

theorem callbackBound_le (F : Formula) (Q : Clause) :
    callbackBound F Q ≤ perClauseCost F (encodeClause Q) := by
  unfold callbackBound perClauseCost ExecClauseRelationScan.Preserving.bound
  nlinarith

theorem callback_contract (mode : Mode) (F : Formula) :
    RecordPrograms.CallbackContractWithOn ports (callback mode) (fun _ => false)
      (perClauseCost F) (invariant F) (SubexpNormalizeProgram.FilterEffect 14 (keep mode F))
      ClausePayload := by
  intro bits tail base hbits hbase
  obtain ⟨Q, rfl⟩ := hbits
  obtain ⟨regs, source, output, payload, rfl⟩ := hbase
  obtain ⟨n, rf, hn, h0, h1, h14, he⟩ :=
    callback_eval mode F Q (flags regs false true false) tail output
  let newOutput := if !(F.any (fun C => test mode C Q)) then
    true :: (Encoding.frame (encodeClause Q) ++ output) else output
  let next := state rf [] [] (encodeFormula F) [] newOutput []
  have hflags : flags rf false true false = rf := by
    simpa only [h0, h1, h14] using flags_self rf
  refine ⟨n, next, hn.trans (callbackBound_le F Q), state_invariant _ _ _ _ _, ?_, ?_⟩
  · simp [SubexpNormalizeProgram.FilterEffect, next, newOutput, state]
  · simpa only [next, record_state, hflags] using he

theorem encodeFormula_records (F : Formula) :
    encodeFormula F = Encoding.encodeList id (formulaRecords F) := by
  induction F with
  | nil => rfl
  | cons C F ih => simpa [encodeFormula, formulaRecords, Encoding.encodeList] using ih

theorem valid_formulaRecords (F : Formula) :
    ∀ bits ∈ formulaRecords F, ClausePayload bits := by
  intro bits hb
  obtain ⟨C, _, rfl⟩ := List.mem_map.mp hb
  exact ⟨C, rfl⟩

theorem filtered_formulaRecords (mode : Mode) (master F : Formula) :
    (formulaRecords F).filter (keep mode master) = formulaRecords (filtered mode master F) := by
  induction F with
  | nil => rfl
  | cons Q F ih =>
    simp only [formulaRecords, filtered] at ih
    cases h : !(master.any (fun C => test mode C Q)) <;>
      simp [formulaRecords, filtered, h, ih]

theorem filtered_length_le (mode : Mode) (master F : Formula) :
    (encodeFormula (filtered mode master F)).length ≤ (encodeFormula F).length :=
  Encoding.length_encodeList_filter_le encodeClause
    (fun Q => !(master.any (fun C => test mode C Q))) F

theorem filter_budget_le (master : Formula) (records : List (List Bool)) :
    3 + RecordPrograms.budget (perClauseCost master) records ≤
      620 * ((encodeFormula master).length + 1) *
        ((Encoding.encodeList id records).length + 1) := by
  induction records with
  | nil => simp [RecordPrograms.budget, Encoding.encodeList]; omega
  | cons bits records ih =>
    simp only [RecordPrograms.budget, perClauseCost, Encoding.length_encodeList_cons, id_eq]
    nlinarith

theorem encoded_reverse_length (records : List (List Bool)) :
    (Encoding.encodeList id records.reverse).length = (Encoding.encodeList id records).length := by
  change (ProgramEncoding.encodeRecords records.reverse).length =
    (ProgramEncoding.encodeRecords records).length
  simp [ProgramEncoding.encodeRecords_length, List.map_reverse]

theorem filterScan_eval (mode : Mode) (master F : Formula) (acc : List (List Bool)) (regs : Regs) :
    ∃ n ≤ 620 * ((encodeFormula master).length + 1) * ((encodeFormula F).length + 1),
      ∃ rf : Regs, Eval (filterScan mode) n
        (state regs [] [] (encodeFormula master) (encodeFormula F) (Encoding.encodeList id acc) [])
        (state rf [] [] (encodeFormula master) []
          (Encoding.encodeList id ((formulaRecords (filtered mode master F)).reverse ++ acc)) []) := by
  let d := state regs [] [] (encodeFormula master) (encodeFormula F) (Encoding.encodeList id acc) []
  obtain ⟨n, next, hn, hnext, hhistory, he⟩ := RecordPrograms.iterate_run_with_on
    ports (callback mode) (fun _ => false) (perClauseCost master) (invariant master)
    (SubexpNormalizeProgram.FilterEffect 14 (keep mode master)) ClausePayload
    (callback_contract mode master) (formulaRecords F) [] d (valid_formulaRecords F)
    (state_invariant _ _ _ _ _) (regs 0) (regs 1) (regs 14)
  have hout := SubexpNormalizeProgram.filterVisits_result 14 (keep mode master) hhistory acc
    (show d.stacks 14 = Encoding.encodeList id acc from rfl)
  obtain ⟨rf, source, output, payload, rfl⟩ := hnext
  have hany : (formulaRecords F).any (fun _ => false) = false := by simp
  have hout' : output = Encoding.encodeList id
      ((formulaRecords (filtered mode master F)).reverse ++ acc) := by
    change output = Encoding.encodeList id
      (((formulaRecords F).filter (keep mode master)).reverse ++ acc) at hout
    simpa only [filtered_formulaRecords] using hout
  refine ⟨n, ?_, flags rf false true false, ?_⟩
  · exact hn.trans (by simpa only [← encodeFormula_records] using filter_budget_le master (formulaRecords F))
  · simpa only [d, List.append_nil, record_state, flags_self, ← encodeFormula_records,
      hany, SubexpNormalizeProgram.unread_false, hout'] using he

theorem copyMaster_eval (regs : Regs) (source output payload : List Bool) :
    Eval copyMaster (7 * source.length + 5)
      (state regs [] [] [] source output payload)
      (state (reset regs) [] [] source source output payload) := by
  have h := ListRegisterProgram.copy_run (13 : Fin 16) 12 9 (0 : Fin 15) 1
    (by decide) (by decide) (by decide) (by decide)
    regs (state regs [] [] [] source output payload).stacks rfl
  have hs : StackRoutines.copyStacks 13 12
      (state regs [] [] [] source output payload).stacks =
      (state (reset regs) [] [] source source output payload).stacks := by
    funext i
    fin_cases i <;> simp [StackRoutines.copyStacks, state]
  rw [hs] at h
  apply Eval.call
  simpa [copyMaster, ListRegisterProgram.Run, reset, state] using h

theorem clearMaster_eval (regs : Regs) (master source output payload : List Bool) :
    Eval (clear 12) (2 * master.length + 3)
      (state regs [] [] master source output payload)
      (state (reset regs) [] [] [] source output payload) := by
  have hs : cleared 12 (state regs [] [] master source output payload) =
      state (reset regs) [] [] [] source output payload := by
    apply congrArg₂ StructuredProgram.State.mk rfl
    funext i
    fin_cases i <;> simp [ state, StackRoutines.clearStacks]
  have h := clear_eval 12 (state regs [] [] master source output payload)
  rw [hs] at h
  simpa [state] using h

theorem pushFalse_eval (stack : Fin 16) (d : Data) : Eval (pushFalse stack) 2 d (pushed stack d) := by
  let middle : Data := ⟨Function.update d.regs 0 false, d.stacks⟩
  have h1 : Eval (RecordPrograms.atom (.set 0 false)) 1 d middle := by
    exact .base (.atom _ _)
  have h2 : Eval (RecordPrograms.atom (.push stack 0)) 1 middle (pushed stack d) := by
    apply Eval.base
    simpa [middle, pushed, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.withPC, StructuredProgram.State.ofCfg, execInstr] using
      StructuredProgram.Eval.atom (StructuredProgram.Atom.push (r := 15) (s := 16) stack 0) middle
  exact h1.seq h2

theorem pushOutput_eval (regs : Regs) (master source output payload : List Bool) :
    Eval (pushFalse 14) 2
      (state regs [] [] master source output payload)
      (state (Function.update regs 0 false) [] [] master source (false :: output) payload) := by
  have hs : pushed 14 (state regs [] [] master source output payload) =
      state (Function.update regs 0 false) [] [] master source (false :: output) payload := by
    apply congrArg₂ StructuredProgram.State.mk rfl
    funext i
    fin_cases i <;> simp [ state]
  simpa only [hs] using pushFalse_eval 14 (state regs [] [] master source output payload)

theorem pushSource_eval (regs : Regs) (master source output payload : List Bool) :
    Eval (pushFalse 13) 2
      (state regs [] [] master source output payload)
      (state (Function.update regs 0 false) [] [] master (false :: source) output payload) := by
  have hs : pushed 13 (state regs [] [] master source output payload) =
      state (Function.update regs 0 false) [] [] master (false :: source) output payload := by
    apply congrArg₂ StructuredProgram.State.mk rfl
    funext i
    fin_cases i <;> simp [ state]
  simpa only [hs] using pushFalse_eval 13 (state regs [] [] master source output payload)

end SubexponentialSAT.ExecClauseFiltersProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecClauseSelfFilterProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Complete fixed-master clause filtering

This wrapper performs the actual initial copy, record scan, cleanup, and
record-order restoration. Its input and output are on stack 13; every other
stack is empty at both boundaries.
-/

namespace SubexponentialSAT.ExecClauseFiltersProgram

open BitProgram StructuredCalls
open ExecClauseRelationScan (Clause Formula Mode encodeClause encodeFormula test)


/-- A complete finite-program execution; the master copy and all temporary
records have been consumed when the ordered output is returned. -/
theorem selfFilter_eval (mode : Mode) (F : Formula) (regs : Regs) :
    ∃ n ≤ 999 * ((encodeFormula F).length + 1) ^ 2, ∃ rf : Regs,
      Eval (selfFilter mode) n
        (state regs [] [] [] (encodeFormula F) [] [])
        (state rf [] [] [] (encodeFormula (filtered mode F F)) [] []) := by
  let firstRegs := Function.update (reset regs) 0 false
  obtain ⟨n, hn, rf, hscan⟩ := filterScan_eval mode F F [] firstRegs
  simp only [List.append_nil] at hscan
  let finalRegs := Function.update (reset rf) 0 false
  obtain ⟨m, hm, hreverse⟩ := ExecClauseFilterReverse.reverse_eval
    (formulaRecords (filtered mode F F)).reverse [] finalRegs
  change Eval ExecClauseFilterReverse.command m
    (state finalRegs [] [] [] (Encoding.encodeList id [])
      (Encoding.encodeList id (formulaRecords (filtered mode F F)).reverse) [])
    (state (flags finalRegs false true false) [] [] []
      (Encoding.encodeList id ((formulaRecords (filtered mode F F)).reverse.reverse ++ [])) [] [])
    at hreverse
  simp only [List.reverse_reverse, List.append_nil, ← encodeFormula_records] at hreverse
  rw [encoded_reverse_length, ← encodeFormula_records] at hm
  have hlength := filtered_length_le mode F F
  have hfull := (copyMaster_eval regs (encodeFormula F) [] []).seq
    ((pushOutput_eval (reset regs) (encodeFormula F) (encodeFormula F) [] []).seq
      (hscan.seq ((clearMaster_eval rf (encodeFormula F) []
        (Encoding.encodeList id (formulaRecords (filtered mode F F)).reverse) []).seq
        ((pushSource_eval (reset rf) [] []
          (Encoding.encodeList id (formulaRecords (filtered mode F F)).reverse) []).seq hreverse))))
  refine ⟨_, ?_, flags finalRegs false true false, hfull⟩
  nlinarith

theorem state_ready (regs : Regs) (source : List Bool) :
    Ready (state regs [] [] [] source [] []) := by
  intro i hi
  fin_cases i <;> simp_all [state]

theorem ready_eq_state (d : Data) (hready : Ready d) :
    d = state d.regs [] [] [] (d.stacks 13) [] [] := by
  apply congrArg₂ StructuredProgram.State.mk rfl
  funext i
  by_cases hi : i = 13
  · subst i
    rfl
  · rw [hready i hi]
    fin_cases i <;> simp_all []

/-- The concrete in-place filter returns exactly the selected ordered list,
with no hidden callback or external execution premise. -/
theorem selfFilter_runsIn (mode : Mode) (F : Formula) (d : Data)
    (hsource : d.stacks 13 = encodeFormula F) (hready : Ready d) :
    ∃ e : Data, Ready e ∧ e.stacks 13 = encodeFormula (filtered mode F F) ∧
      RunsIn (selfFilterProgram mode) (1000 * ((encodeFormula F).length + 1) ^ 2)
        (d.withPC (some (selfFilterProgram mode).entry)) (e.withPC none) := by
  obtain ⟨n, hn, rf, he⟩ := selfFilter_eval mode F d.regs
  have hd : d = state d.regs [] [] [] (encodeFormula F) [] [] := by
    simpa only [hsource] using ready_eq_state d hready
  refine ⟨state rf [] [] [] (encodeFormula (filtered mode F F)) [] [],
    state_ready _ _, rfl, n + 1, ?_, ?_⟩
  · have hpos : 0 < ((encodeFormula F).length + 1) ^ 2 := pow_pos (by omega) _
    omega
  · have ht := compiled_halt_trace he 13 13
    change Trace (selfFilterProgram mode) (n + 1)
      ((state d.regs [] [] [] (encodeFormula F) [] []).withPC
        (some (selfFilterProgram mode).entry)) _ at ht
    simpa only [← hd] using ht

end SubexponentialSAT.ExecClauseFiltersProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecCNFCodeTransport
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Exact list transport through literal codes

These equalities preserve clause order and the last-occurrence conventions.
They connect the encoded normalization programs to the typed executable CNF
operations, rather than identifying only their finite-set semantics.
-/

namespace SubexponentialSAT.ExecCNFCodeTransport

open ExecCNF

universe u v
variable {α : Type u} {β : Type v} [DecidableEq α] [DecidableEq β]

omit [DecidableEq α] [DecidableEq β] in
private theorem filter_map_comm (f : α → β) (p : α → Bool) (q : β → Bool)
    (h : ∀ x, q (f x) = p x) (L : List α) :
    (L.map f).filter q = (L.filter p).map f := by
  induction L with
  | nil => rfl
  | cons x xs ih => cases hx : p x <;> simp [ h, hx, ih]

@[simp] theorem removeTautologies_map (f : α → β) (hf : Function.Injective f)
    (negα : α → α) (negβ : β → β) (hn : ∀ x, f (negα x) = negβ (f x))
    (F : Formula α) : removeTautologies negβ (F.map (List.map f)) =
      (removeTautologies negα F).map (List.map f) := by
  apply filter_map_comm (List.map f)
  intro C
  simp only [tautology_map f hf negα negβ hn]

@[simp] theorem absorb_map (f : α → β) (hf : Function.Injective f)
    (F : Formula α) : absorb (F.map (List.map f)) = (absorb F).map (List.map f) := by
  unfold absorb
  rw [dedupClauses_map f hf]
  apply filter_map_comm (List.map f)
  intro C
  simp only [List.any_map, Function.comp_def, strictSubset_map f hf]

@[simp] theorem normalize_map (f : α → β) (hf : Function.Injective f)
    (negα : α → α) (negβ : β → β) (hn : ∀ x, f (negα x) = negβ (f x))
    (F : Formula α) : ExecCNF.normalize negβ (F.map (List.map f)) =
      (ExecCNF.normalize negα F).map (List.map f) := by
  simp only [ExecCNF.normalize, cleanLiterals_map f hf,
    removeTautologies_map f hf negα negβ hn, absorb_map f hf]

@[simp] theorem eraseClauses_map (f : α → β) (hf : Function.Injective f)
    (F S : Formula α) : eraseClauses (F.map (List.map f)) (S.map (List.map f)) =
      (eraseClauses F S).map (List.map f) := by
  apply filter_map_comm (List.map f)
  intro C
  simp only [List.any_map, Function.comp_def, equivalent_map f hf]

/-- The actual petal filter commutes with injective literal encoding. -/
theorem petal_filter_map (f : α → β) (hf : Function.Injective f)
    (C H : Clause α) :
    (C.map f).filter (fun x => !decide (x ∈ H.map f)) =
      (C.filter (fun x => !decide (x ∈ H))).map f := by
  apply filter_map_comm f
  intro x
  simp [List.mem_map, hf.eq_iff]

theorem petal_family_map (f : α → β) (hf : Function.Injective f)
    (G : Formula α) (H : Clause α) :
    (G.map (List.map f)).map (fun C => C.filter (fun x => !decide (x ∈ H.map f))) =
      (G.map (fun C => C.filter (fun x => !decide (x ∈ H)))).map (List.map f) := by
  simp only [List.map_map]
  apply List.map_congr_left
  intro C _
  exact petal_filter_map f hf C H

end SubexponentialSAT.ExecCNFCodeTransport

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecLiteralDedupProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.size_forCmd _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_equivalent _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_reverse _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_stacks _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_strict _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Actual stable literal deduplication

The fixed program tests each record against the remaining records, retains its
last occurrence, and restores record order. All membership, copy, emission,
and reversal calls are concrete finite programs with measured executions.
-/

namespace SubexponentialSAT.ExecLiteralDedupProgram

open BitProgram StructuredCalls

theorem emitReg_injective : Function.Injective emitReg := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [emitReg]

theorem emitStack_injective : Function.Injective emitStack := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [emitStack]

private theorem embed_restricted {r s R S : ℕ}
    (reg : Fin r → Fin R) (stk : Fin s → Fin S)
    (hr : Function.Injective reg) (hs : Function.Injective stk)
    (frame : State R S) :
    embedState reg stk frame ⟨frame.regs ∘ reg, frame.stacks ∘ stk⟩ = frame := by
  cases frame with
  | mk regs stackValues =>
      unfold embedState
      congr 1
      · funext i
        by_cases h : ∃ j, reg j = i
        · obtain ⟨j, rfl⟩ := h
          exact hr.extend_apply _ _ _
        · exact Function.extend_apply' _ _ _ h
      · funext i
        by_cases h : ∃ j, stk j = i
        · obtain ⟨j, rfl⟩ := h
          exact hs.extend_apply _ _ _
        · exact Function.extend_apply' _ _ _ h

theorem emitCall_eval (selected : Bool) (bits : List Bool) (d : Data)
    (hquery : d.stacks 1 = bits.reverse) (hselected : d.regs 9 = selected) :
    ∃ e : Data,
      Eval emitCall (SubexpNormalizeProgram.emitIfSelectedSteps selected bits + 1) d e ∧
      e.stacks 0 = d.stacks 0 ∧ e.stacks 1 = [] ∧
      e.stacks 2 = (if selected then true :: (Encoding.frame bits ++ d.stacks 2) else d.stacks 2) ∧
      e.stacks 3 = d.stacks 3 ∧ e.stacks 4 = d.stacks 4 ∧
      e.stacks 5 = d.stacks 5 ∧ e.stacks 6 = d.stacks 6 ∧ e.stacks 7 = d.stacks 7 ∧
      e.regs 7 = false ∧ e.regs 8 = true ∧ e.regs 9 = false := by
  let a : State 3 4 := ⟨d.regs ∘ emitReg, d.stacks ∘ emitStack⟩
  have ha : a = SubexpNormalizeProgram.filterState (d.regs 7) (d.regs 8) selected
      (d.stacks 0) (d.stacks 7) (d.stacks 2) bits.reverse := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i
      fin_cases i <;> simp [ emitReg, hselected]
    · funext i
      fin_cases i <;> simp [ emitStack, hquery]
  have ht := SubexpNormalizeProgram.emitIfSelected_trace selected bits
    (d.stacks 0) (d.stacks 7) (d.stacks 2) (d.regs 7) (d.regs 8)
  rw [← ha] at ht
  have he := eval_call_lifted SubexpNormalizeProgram.emitIfSelectedProgram
    emitReg emitStack d emitReg_injective emitStack_injective ht
  rw [embed_restricted emitReg emitStack emitReg_injective emitStack_injective d] at he
  let b := SubexpNormalizeProgram.filterState false true false
    (d.stacks 0) (d.stacks 7)
    (if selected then true :: (Encoding.frame bits ++ d.stacks 2) else d.stacks 2) []
  let e := embedState emitReg emitStack d b
  have hstack (i : Fin 4) : e.stacks (emitStack i) = b.stacks i :=
    embedState_stack _ _ _ _ emitStack_injective i
  have hreg (i : Fin 3) : e.regs (emitReg i) = b.regs i :=
    embedState_register _ _ _ _ emitReg_injective i
  refine ⟨e, he, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [emitStack, b, SubexpNormalizeProgram.filterState] using hstack 0
  · simpa [emitStack, b, SubexpNormalizeProgram.filterState] using hstack 3
  · simpa [emitStack, b, SubexpNormalizeProgram.filterState] using hstack 2
  · exact embedState_stack_frame _ _ _ _ _ (by decide)
  · exact embedState_stack_frame _ _ _ _ _ (by decide)
  · exact embedState_stack_frame _ _ _ _ _ (by decide)
  · exact embedState_stack_frame _ _ _ _ _ (by decide)
  · simpa [emitStack, b, SubexpNormalizeProgram.filterState] using hstack 1
  · simpa [emitReg, b, SubexpNormalizeProgram.filterState] using hreg 0
  · simpa [emitReg, b, SubexpNormalizeProgram.filterState] using hreg 1
  · simpa [emitReg, b, SubexpNormalizeProgram.filterState] using hreg 2

theorem reverseStack_injective : Function.Injective reverseStack := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [reverseStack]

theorem reverseCall_eval (records acc : List (List Bool)) (d : Data)
    (hsource : d.stacks 2 = Encoding.encodeList id records)
    (houtput : d.stacks 0 = Encoding.encodeList id acc) (hpayload : d.stacks 1 = []) :
    ∃ n ≤ 10 * (Encoding.encodeList id records).length, ∃ e : Data,
      Eval reverseCall n d e ∧
      e.stacks 0 = Encoding.encodeList id (records.reverse ++ acc) ∧
      e.stacks 1 = [] ∧ e.stacks 2 = [] ∧
      e.stacks 3 = d.stacks 3 ∧ e.stacks 4 = d.stacks 4 ∧
      e.stacks 5 = d.stacks 5 ∧ e.stacks 6 = d.stacks 6 ∧ e.stacks 7 = d.stacks 7 := by
  let a : State 3 4 := ⟨d.regs ∘ emitReg, d.stacks ∘ reverseStack⟩
  have ha : a = SubexpNormalizeProgram.filterState (d.regs 7) (d.regs 8) (d.regs 9)
      (Encoding.encodeList id records) (d.stacks 7) (Encoding.encodeList id acc) [] := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i
      fin_cases i <;> simp [ emitReg ]
    · funext i
      fin_cases i <;> simp [ reverseStack,
        hsource, houtput, hpayload]
  obtain ⟨n, hn, ht⟩ := SubexpNormalizeProgram.reverseRecords_runsIn records acc []
    (d.stacks 7) (d.regs 7) (d.regs 8) (d.regs 9)
  simp only [List.append_nil] at ht
  rw [← ha] at ht
  have he := eval_call_lifted SubexpNormalizeProgram.reverseRecordsProgram
    emitReg reverseStack d emitReg_injective reverseStack_injective ht
  rw [embed_restricted emitReg reverseStack emitReg_injective reverseStack_injective d] at he
  let b := SubexpNormalizeProgram.filterState false true false [] (d.stacks 7)
    (Encoding.encodeList id (records.reverse ++ acc)) []
  let e := embedState emitReg reverseStack d b
  have hstack (i : Fin 4) : e.stacks (reverseStack i) = b.stacks i :=
    embedState_stack _ _ _ _ reverseStack_injective i
  refine ⟨n, hn, e, he, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [reverseStack, b, SubexpNormalizeProgram.filterState] using hstack 2
  · simpa [reverseStack, b, SubexpNormalizeProgram.filterState] using hstack 3
  · simpa [reverseStack, b, SubexpNormalizeProgram.filterState] using hstack 0
  · exact embedState_stack_frame _ _ _ _ _ (by decide)
  · exact embedState_stack_frame _ _ _ _ _ (by decide)
  · exact embedState_stack_frame _ _ _ _ _ (by decide)
  · exact embedState_stack_frame _ _ _ _ _ (by decide)
  · simpa [reverseStack, b, SubexpNormalizeProgram.filterState] using hstack 1

theorem encoded_reverse_length (records : List (List Bool)) :
    (Encoding.encodeList id records.reverse).length = (Encoding.encodeList id records).length := by
  change (ProgramEncoding.encodeRecords records.reverse).length =
    (ProgramEncoding.encodeRecords records).length
  simp [ProgramEncoding.encodeRecords_length, List.map_reverse]

end SubexponentialSAT.ExecLiteralDedupProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecClauseDedupProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.size_forCmd _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecPetalFamilyProgram.mapPayload_encodeClause _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# A fixed program for last-occurrence clause deduplication

The current clause is compared with the unread suffix using actual set
equivalence of its literal records. The suffix copy is cleared after each
query, and the final record reversal restores the prescribed clause order.
-/

namespace SubexponentialSAT.ExecClauseDedupProgram

open BitProgram StructuredCalls
open ExecClauseRelationScan (Clause Formula encodeClause encodeFormula)
open ExecClauseFiltersProgram (Regs Data state reset flags)

theorem clean_canonical (regs : Regs) (source output payload : List Bool) :
    Clean (state regs [] [] [] source output payload) := by
  intro i
  fin_cases i <;> rfl

theorem eq_canonical (d : Data) (hc : Clean d) :
    d = state d.regs [] [] [] (d.stacks 13) (d.stacks 14) (d.stacks 15) := by
  apply congrArg₂ StructuredProgram.State.mk rfl
  funext i
  fin_cases i <;> first
    | exact hc 0
    | exact hc 1
    | exact hc 2
    | exact hc 3
    | exact hc 4
    | exact hc 5
    | exact hc 6
    | exact hc 7
    | exact hc 8
    | exact hc 9
    | exact hc 10
    | exact hc 11
    | exact hc 12
    | rfl

theorem copySuffix_eval (regs : Regs) (source output payload : List Bool) :
    Eval copySuffix (7 * source.length + 5)
      (state regs [] [] [] source output payload)
      (state (reset regs) [] [] source source output payload) := by
  have h := ListRegisterProgram.copy_run (r := 15) (s := 16)
    13 12 9 0 1 (by decide) (by decide) (by decide) (by decide)
    regs (state regs [] [] [] source output payload).stacks (by rfl)
  have hs : StackRoutines.copyStacks 13 12
      (state regs [] [] [] source output payload).stacks =
      (state (reset regs) [] [] source source output payload).stacks := by
    funext i
    fin_cases i <;> simp [StackRoutines.copyStacks, state]
  rw [hs] at h
  apply Eval.call
  simpa [ListRegisterProgram.Run, StructuredProgram.State.withPC, state, reset] using h

theorem clearMaster_eval (regs : Regs) (master source output payload : List Bool) :
    Eval (ExecClauseFiltersProgram.clear 12) (2 * master.length + 3)
      (state regs [] [] master source output payload)
      (state (reset regs) [] [] [] source output payload) := by
  have heq : ExecClauseFiltersProgram.cleared 12 (state regs [] [] master source output payload) =
      state (reset regs) [] [] [] source output payload := by
    apply congrArg₂ StructuredProgram.State.mk rfl
    funext i
    fin_cases i <;> simp [ state, StackRoutines.clearStacks]
  have h := ExecClauseFiltersProgram.clear_eval 12
    (state regs [] [] master source output payload)
  rw [heq] at h
  simpa [state] using h

theorem equivalent_comm {α : Type*} [DecidableEq α] (C D : List α) :
    ExecCNF.equivalent C D = ExecCNF.equivalent D C := by
  exact Bool.and_comm _ _

theorem any_equivalent (rest : Formula) (clause : Clause) :
    rest.any (fun C => ExecClauseRelationScan.test .equivalent C clause) =
      rest.any (fun C => ExecCNF.equivalent clause C) := by
  congr 1
  funext C
  exact equivalent_comm C clause

theorem callback_canonical (rest : Formula) (clause : Clause) (regs : Regs)
    (output : List Bool) :
    ∃ (n : ℕ) (rf : Regs), n ≤ callbackBound rest clause ∧
      rf 0 = false ∧ rf 1 = false ∧ rf 14 = false ∧
      Eval callback n
        (state regs [] [] [] (encodeFormula rest) output (encodeClause clause).reverse)
        (state rf [] [] [] (encodeFormula rest)
          (if rest.any (fun C => ExecCNF.equivalent clause C) then output
            else true :: (Encoding.frame (encodeClause clause) ++ output)) []) := by
  obtain ⟨n, rf, hn, h0, h1, h14, he⟩ :=
    ExecClauseFiltersProgram.callback_eval .equivalent rest clause (reset regs)
      (encodeFormula rest) output
  rw [any_equivalent] at he
  have hout : (if !(rest.any (fun C => ExecCNF.equivalent clause C)) then
      true :: (Encoding.frame (encodeClause clause) ++ output) else output) =
      (if rest.any (fun C => ExecCNF.equivalent clause C) then output
        else true :: (Encoding.frame (encodeClause clause) ++ output)) := by
    cases rest.any (fun C => ExecCNF.equivalent clause C) <;> rfl
  rw [hout] at he
  refine ⟨(7 * (encodeFormula rest).length + 5) + (n + (2 * (encodeFormula rest).length + 3)),
    reset rf, ?_, ?_, ?_, ?_, ?_⟩
  · unfold callbackBound
    omega
  · simp [reset, readRegs]
  · simp [reset, readRegs]
  · simpa [reset, readRegs] using h14
  · exact Eval.seq (copySuffix_eval regs _ _ _) (Eval.seq he (clearMaster_eval rf _ _ _ _))

theorem callback_state_eval (rest : Formula) (clause : Clause) (base : Data)
    (hc : Clean base) :
    ∃ (n : ℕ) (next : Data), n ≤ callbackBound rest clause ∧ Clean next ∧
      next.stacks 14 = (if rest.any (fun C => ExecCNF.equivalent clause C) then base.stacks 14
        else true :: (Encoding.frame (encodeClause clause) ++ base.stacks 14)) ∧
      Eval callback n
        (RecordPrograms.state ports base false true false (encodeFormula rest) (encodeClause clause).reverse)
        (RecordPrograms.state ports next false false false (encodeFormula rest) []) := by
  let d := RecordPrograms.state ports base false true false (encodeFormula rest) (encodeClause clause).reverse
  have hd : Clean d := (clean_state _ _ _ _ _ _).mpr hc
  have hrepr : d = state d.regs [] [] [] (encodeFormula rest) (base.stacks 14)
      (encodeClause clause).reverse := by
    simpa [d, RecordPrograms.state, ports] using eq_canonical d hd
  obtain ⟨n, rf, hn, h0, h1, h14, he⟩ := callback_canonical rest clause d.regs (base.stacks 14)
  rw [← hrepr] at he
  let next := state rf [] [] [] (encodeFormula rest)
    (if rest.any (fun C => ExecCNF.equivalent clause C) then base.stacks 14
      else true :: (Encoding.frame (encodeClause clause) ++ base.stacks 14)) []
  have hend : RecordPrograms.state ports next false false false (encodeFormula rest) [] = next :=
    RecordPrograms.state_eq_self ports next false false false _ [] h0 h1 h14 rfl rfl
  refine ⟨n, next, hn, clean_canonical _ _ _ _, rfl, ?_⟩
  rw [hend]
  exact he

theorem encodeFormula_records (formula : Formula) :
    encodeFormula formula = Encoding.encodeList id (formula.map encodeClause) := by
  induction formula with
  | nil => rfl
  | cons clause rest ih =>
      exact congrArg (fun tail => true :: (Encoding.frame (encodeClause clause) ++ tail)) ih

theorem loop_run (formula : Formula) (acc : List (List Bool)) (base : Data)
    (hc : Clean base) (hacc : base.stacks 14 = Encoding.encodeList id acc) :
    ∃ (n : ℕ) (next : Data), n ≤ 1 + budget formula ∧ Clean next ∧
      next.stacks 14 = Encoding.encodeList id (((ExecCNF.dedupClauses formula).map encodeClause).reverse ++ acc) ∧
      Eval (RecordPrograms.loop ports callback) n
        (RecordPrograms.afterTag ports base (formula.map encodeClause) [])
        (RecordPrograms.state ports next false true false [] []) := by
  induction formula generalizing base acc with
  | nil =>
      refine ⟨1, base, by simp [budget], hc, ?_, ?_⟩
      · simpa [ExecCNF.dedupClauses] using hacc
      · apply Eval.while_false
        simp [RecordPrograms.afterTag]
  | cons clause rest ih =>
      obtain ⟨n, middle, hn, hmiddle, hout, he⟩ := callback_state_eval rest clause base hc
      let acc' := if rest.any (fun C => ExecCNF.equivalent clause C) then acc else encodeClause clause :: acc
      have hacc' : middle.stacks 14 = Encoding.encodeList id acc' := by
        cases h : rest.any (fun C => ExecCNF.equivalent clause C) <;>
          simpa [acc', h, hacc, Encoding.encodeList] using hout
      obtain ⟨m, next, hm, hnext, hresult, hrest⟩ := ih acc' middle hmiddle hacc'
      have hreader : Eval (RecordPrograms.reader ports) (6 * (encodeClause clause).length + 4)
          (RecordPrograms.afterTag ports base ((clause :: rest).map encodeClause) [])
          (RecordPrograms.state ports base false true false (encodeFormula rest) (encodeClause clause).reverse) := by
        simpa [RecordPrograms.afterTag, ← encodeFormula_records] using RecordPrograms.reader_eval ports base
          (encodeClause clause) (Encoding.encodeList id (rest.map encodeClause)) [] true true false
      have hbranch : Eval
          (.ite ports.found (RecordPrograms.atom (.set ports.tag false))
            (RecordPrograms.atom (.pop ports.source ports.tag ports.present))) 2
          (RecordPrograms.state ports middle false false false (encodeFormula rest) [])
          (RecordPrograms.afterTag ports middle (rest.map encodeClause) []) := by
        apply Eval.ite_false (by simp)
        simpa [← encodeFormula_records] using RecordPrograms.pop_list_eval ports middle
          (rest.map encodeClause) [] false false
      have hbody := Eval.seq hreader (Eval.seq he hbranch)
      have hrun := Eval.while_true (body := RecordPrograms.body ports callback)
        (by simp [RecordPrograms.afterTag]) hbody hrest
      refine ⟨(6 * (encodeClause clause).length + 4 + (n + 2)) + m + 1,
        next, ?_, hnext, ?_, hrun⟩
      · simp only [budget]
        omega
      · cases h : rest.any (fun C => ExecCNF.equivalent clause C) <;>
          simpa [ExecCNF.dedupClauses, h, acc', List.reverse_cons, List.append_assoc] using hresult

theorem scan_eval (formula : Formula) (acc : List (List Bool)) (base : Data)
    (hc : Clean base) (hacc : base.stacks 14 = Encoding.encodeList id acc) (v pr f : Bool) :
    ∃ (n : ℕ) (next : Data), n ≤ 3 + budget formula ∧ Clean next ∧
      next.stacks 14 = Encoding.encodeList id (((ExecCNF.dedupClauses formula).map encodeClause).reverse ++ acc) ∧
      Eval scan n (RecordPrograms.state ports base v pr f (encodeFormula formula) [])
        (RecordPrograms.state ports next false true false [] []) := by
  obtain ⟨n, next, hn, hnext, hout, hloop⟩ := loop_run formula acc base hc hacc
  refine ⟨1 + (1 + n), next, by omega, hnext, hout, ?_⟩
  rw [encodeFormula_records]
  apply Eval.seq (RecordPrograms.set_found_eval ports base v pr f false _ [])
  apply Eval.seq _ hloop
  simpa using RecordPrograms.pop_list_eval ports base (formula.map encodeClause) [] v pr

theorem budget_le (formula : Formula) : budget formula ≤ 1000 * (encodeFormula formula).length ^ 2 := by
  induction formula with
  | nil => simp [budget, encodeFormula]
  | cons clause rest ih =>
      change budget rest ≤ 1000 * (Encoding.encodeList encodeClause rest).length ^ 2 at ih
      simp only [budget, callbackBound, ExecClauseFiltersProgram.callbackBound,
        ExecClauseRelationScan.Preserving.bound, encodeFormula, Encoding.length_encodeList_cons]
      nlinarith [Nat.zero_le ((encodeClause clause).length * (encodeClause clause).length),
        Nat.zero_le ((encodeClause clause).length * (Encoding.encodeList encodeClause rest).length)]

theorem encoded_dedup_length_le (formula : Formula) :
    (encodeFormula (ExecCNF.dedupClauses formula)).length ≤ (encodeFormula formula).length := by
  induction formula with
  | nil => rfl
  | cons clause rest ih =>
      unfold ExecCNF.dedupClauses
      split
      · simp only [encodeFormula, Encoding.length_encodeList_cons]
        exact ih.trans (by simp [encodeFormula])
      · simpa only [encodeFormula, Encoding.length_encodeList_cons] using
          Nat.add_le_add_left ih (2 * (encodeClause clause).length + 2)

theorem reverseCall_eval (records acc : List (List Bool)) (d : Data) (hc : Clean d)
    (hs : d.stacks 14 = Encoding.encodeList id records)
    (ho : d.stacks 13 = Encoding.encodeList id acc) (hp : d.stacks 15 = []) :
    ∃ n ≤ 10 * (Encoding.encodeList id records).length, ∃ e : Data,
      Eval reverseCall n d e ∧ Clean e ∧
      e.stacks 13 = Encoding.encodeList id (records.reverse ++ acc) ∧
      e.stacks 14 = [] ∧ e.stacks 15 = [] := by
  have hd : d = ExecClauseFilterReverse.state d.regs
      (Encoding.encodeList id acc) (Encoding.encodeList id records) [] := by
    simpa only [hs, ho, hp, ExecClauseFiltersProgram.state,
      ExecClauseFilterReverse.state] using eq_canonical d hc
  obtain ⟨n, hn, he⟩ := ExecClauseFilterReverse.reverse_eval records acc d.regs
  rw [← hd] at he
  refine ⟨n, hn, _, he, ?_, rfl, rfl, rfl⟩
  exact clean_canonical _ _ _ _

theorem pushFalse_eval (stack : Fin 16) (d : Data) : Eval (pushFalse stack) 2 d (pushed stack d) := by
  let middle : Data := ⟨Function.update d.regs 0 false, d.stacks⟩
  have h₁ : Eval (RecordPrograms.atom (.set 0 false)) 1 d middle := by
    apply Eval.base
    simpa [middle, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.withPC, StructuredProgram.State.ofCfg, execInstr] using
      StructuredProgram.Eval.atom (StructuredProgram.Atom.set (r := 15) (s := 16) 0 false) d
  have h₂ : Eval (RecordPrograms.atom (.push stack 0)) 1 middle (pushed stack d) := by
    apply Eval.base
    simpa [middle, pushed, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.withPC, StructuredProgram.State.ofCfg, execInstr] using
      StructuredProgram.Eval.atom (StructuredProgram.Atom.push (r := 15) (s := 16) stack 0) middle
  exact Eval.seq h₁ h₂

theorem ready_iff (d : Data) : Ready d ↔ Clean d ∧ d.stacks 14 = [] ∧ d.stacks 15 = [] := by
  constructor
  · intro h
    exact ⟨fun i => h (workPort i) (workPort_ne_source i), h 14 (by decide), h 15 (by decide)⟩
  · rintro ⟨hc, h14, h15⟩ i hi
    fin_cases i <;> first
      | exact hc 0
      | exact hc 1
      | exact hc 2
      | exact hc 3
      | exact hc 4
      | exact hc 5
      | exact hc 6
      | exact hc 7
      | exact hc 8
      | exact hc 9
      | exact hc 10
      | exact hc 11
      | exact hc 12
      | exact (hi rfl).elim
      | exact h14
      | exact h15

theorem command_eval (formula : Formula) (d : Data)
    (hsource : d.stacks 13 = encodeFormula formula) (hready : Ready d) :
    ∃ n ≤ 1000 * (encodeFormula formula).length ^ 2 + 10 * (encodeFormula formula).length + 7,
      ∃ e : Data, Eval command n d e ∧ Ready e ∧
        e.stacks 13 = encodeFormula (ExecCNF.dedupClauses formula) := by
  rcases (ready_iff d).mp hready with ⟨hclean, houtput, hpayload⟩
  let a := pushed 14 d
  have ha : Clean a := by
    simpa [a, pushed, Clean] using hclean
  have hao : a.stacks 14 = Encoding.encodeList id [] := by
    simp [a, pushed, houtput, Encoding.encodeList]
  obtain ⟨n, next, hn, hnext, hout, hs⟩ := scan_eval formula [] a ha hao
    (a.regs 0) (a.regs 1) (a.regs 14)
  have hstart : RecordPrograms.state ports a (a.regs 0) (a.regs 1) (a.regs 14)
      (encodeFormula formula) [] = a := by
    apply RecordPrograms.state_eq_self
    · rfl
    · rfl
    · rfl
    · simpa [a, pushed, ports] using hsource
    · simpa [a, pushed, ports] using hpayload
  rw [hstart] at hs
  let b := RecordPrograms.state ports next false true false [] []
  let c := pushed 13 b
  have hc : Clean c := by
    simpa [c, pushed, b, Clean, RecordPrograms.state, ports] using hnext
  have hc14 : c.stacks 14 =
      Encoding.encodeList id ((ExecCNF.dedupClauses formula).map encodeClause).reverse := by
    simpa [c, pushed, b] using hout
  have hc13 : c.stacks 13 = Encoding.encodeList id [] := by
    simp [c, pushed, b, RecordPrograms.state, ports, Encoding.encodeList]
  have hc15 : c.stacks 15 = [] := by
    simp [c, pushed, b, RecordPrograms.state, ports]
  obtain ⟨m, hm, e, he, hce, he13, he14, he15⟩ :=
    reverseCall_eval ((ExecCNF.dedupClauses formula).map encodeClause).reverse [] c hc hc14 hc13 hc15
  have hcost := budget_le formula
  have hlength := encoded_dedup_length_le formula
  rw [ExecLiteralDedupProgram.encoded_reverse_length, ← encodeFormula_records] at hm
  refine ⟨2 + (n + (2 + m)), ?_, e, ?_, (ready_iff e).mpr ⟨hce, he14, he15⟩, ?_⟩
  · omega
  · exact Eval.seq (pushFalse_eval 14 d) (Eval.seq hs (Eval.seq (pushFalse_eval 13 b) he))
  · simpa only [List.reverse_reverse, List.append_nil, ← encodeFormula_records] using he13

theorem generic_runsIn (formula : Formula) (d : Data)
    (hsource : d.stacks 13 = encodeFormula formula) (hready : Ready d) :
    ∃ e : Data, Ready e ∧ e.stacks 13 = encodeFormula (ExecCNF.dedupClauses formula) ∧
      RunsIn program (1200 * ((encodeFormula formula).length + 1) ^ 2)
        (d.withPC (some program.entry)) (e.withPC none) := by
  obtain ⟨n, hn, e, he, hready', hout⟩ := command_eval formula d hsource hready
  refine ⟨e, hready', hout, n + 1, ?_, compiled_halt_trace he 13 13⟩
  nlinarith

theorem dedup_codes (formula : List (List ℕ)) :
    ExecCNF.dedupClauses (ExecClauseRelationScan.codeFormula formula) =
      ExecClauseRelationScan.codeFormula (ExecCNF.dedupClauses formula) :=
  ExecCNFCodeTransport.dedupClauses_map Encoding.encodeNat Encoding.encodeNat_injective formula

/-- The fixed program implements precisely the executable normalizer's
last-occurrence clause deduplication, including differently ordered clauses. -/
theorem program_runsIn (formula : List (List ℕ)) (d : Data)
    (hsource : d.stacks 13 = formulaCode formula) (hready : Ready d) :
    ∃ e : Data, Ready e ∧ e.stacks 13 = formulaCode (ExecCNF.dedupClauses formula) ∧
      RunsIn program (1200 * ((formulaCode formula).length + 1) ^ 2)
        (d.withPC (some program.entry)) (e.withPC none) := by
  have hs : d.stacks 13 = encodeFormula (ExecClauseRelationScan.codeFormula formula) := by
    simpa only [formulaCode, ExecClauseRelationScan.encodeFormula_codes] using hsource
  obtain ⟨e, he, hout, hr⟩ := generic_runsIn (ExecClauseRelationScan.codeFormula formula) d hs hready
  rw [dedup_codes, ExecClauseRelationScan.encodeFormula_codes] at hout
  exact ⟨e, he, hout, by
    simpa only [formulaCode, ExecClauseRelationScan.encodeFormula_codes] using hr⟩

end SubexponentialSAT.ExecClauseDedupProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SubexpNegatedQueryProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.size_forCmd _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_stack_self _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_one _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_three _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_two _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_zero _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_equivalent _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_reverse _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_stacks _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_strict _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.NegatedCoreProgram.unitCode_encodeNat _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.SubexpTautologyProgram.oppositePresent_encodeNat _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Preserving complemented-literal queries

The clause iterator supplies a literal's unary word in reverse order. This
fixed program preserves that query on stack 0 and writes the reversed unary
word for the opposite literal on stack 1. Stacks 2 and 3 are empty workspaces
on entry and return. All costs below count actual finite-program transitions.
-/

namespace SubexponentialSAT.SubexpNegatedQueryProgram

open BitProgram StructuredCalls
open ParserProgram (pair)

theorem negatePorts_injective : Function.Injective negatePorts := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [negatePorts] at h ⊢

theorem copyQuery_eval (query : List Bool) (v p : Bool) :
    Eval (.call copyQuery) (7 * query.length + 5)
      (state v p query [] [] []) (state false false query [] query []) := by
  have h := StackRoutines.copyProgram_trace (0 : Fin 4) 2 3 (0 : Fin 2) 1
    (by decide) (by decide) (by decide) (by decide)
    (pair v p) (slots query [] [] []) rfl
  have hh := StackRoutines.halt_after_trace copyQuery h 7 rfl rfl
  apply Eval.call
  simpa [copyQuery, StackRoutines.copyResult, StackRoutines.copyStacks,
    readRegs, state, StructuredProgram.State.withPC, Nat.add_assoc] using hh

theorem reverseWork_eval (query work : List Bool) (v p : Bool) :
    Eval (.call reverseWork) (9 * work.length + 7)
      (state v p query [] work []) (state false false query [] work.reverse []) := by
  have h := StackRoutines.reverseProgram_trace (2 : Fin 4) 1 3 (0 : Fin 2) 1
    (by decide) (by decide) (by decide) (by decide)
    (pair v p) (slots query [] work []) rfl rfl
  have hh := StackRoutines.halt_after_trace reverseWork h 9 rfl rfl
  apply Eval.call
  simpa [reverseWork, StackRoutines.reverseResult, StackRoutines.reverseStacks,
    readRegs, state, StructuredProgram.State.withPC, Nat.add_assoc] using hh

theorem reverseResult_eval (query result : List Bool) (v p : Bool) :
    Eval (.call reverseResult) (9 * result.length + 7)
      (state v p query result [] []) (state false false query result.reverse [] []) := by
  have h := StackRoutines.reverseProgram_trace (1 : Fin 4) 2 3 (0 : Fin 2) 1
    (by decide) (by decide) (by decide) (by decide)
    (pair v p) (slots query result [] []) rfl rfl
  have hh := StackRoutines.halt_after_trace reverseResult h 9 rfl rfl
  apply Eval.call
  simpa [reverseResult, StackRoutines.reverseResult, StackRoutines.reverseStacks,
    readRegs, state, StructuredProgram.State.withPC, Nat.add_assoc] using hh

theorem extend_negate_slots (query input output : List Bool) :
    Function.extend negatePorts (pair input output) (slots query [] [] []) =
      slots query output input [] := by
  funext i
  fin_cases i
  · apply Function.extend_apply'
    rintro ⟨j, hj⟩
    fin_cases j <;> simp [negatePorts] at hj
  · exact negatePorts_injective.extend_apply _ _ 1
  · exact negatePorts_injective.extend_apply _ _ 0
  · apply Function.extend_apply'
    rintro ⟨j, hj⟩
    fin_cases j <;> simp [negatePorts] at hj

theorem embed_negate_state (query input output : List Bool) (v p : Bool) :
    embedState id negatePorts (state false false query [] [] [])
      ⟨pair v p, pair input output⟩ = state v p query output input [] := by
  simp [embedState, state, extend_negate_slots]

theorem negateWork_eval (c : ℕ) (query : List Bool) (v p : Bool) :
    Eval (.call negateWork) (SubexpNormalizeProgram.negateSteps c)
      (state v p query [] (Encoding.encodeNat c) [])
      (state false false query (Encoding.encodeNat (SubexpFrontend.negateCode c)) [] []) := by
  have h : Trace SubexpNormalizeProgram.negateProgram
      (SubexpNormalizeProgram.negateSteps c)
      ((⟨pair v p, pair (Encoding.encodeNat c) []⟩ : State 2 2).withPC
        (some SubexpNormalizeProgram.negateProgram.entry))
      ((⟨pair false false, pair [] (Encoding.encodeNat (SubexpFrontend.negateCode c))⟩ :
        State 2 2).withPC none) := by
    simpa [StructuredProgram.State.withPC, SubexpNormalizeProgram.negateProgram,
      ParserProgram.cfg] using SubexpNormalizeProgram.negate_trace c [] [] v p
  have he := eval_call_lifted SubexpNormalizeProgram.negateProgram id negatePorts
    (state false false query [] [] []) Function.injective_id negatePorts_injective h
  simpa only [embed_negate_state, negateWork] using he

theorem command_eval (c : ℕ) (v p : Bool) :
    Eval command (steps c - 1)
      (state v p (Encoding.encodeNat c).reverse [] [] [])
      (state false false (Encoding.encodeNat c).reverse
        (Encoding.encodeNat (SubexpFrontend.negateCode c)).reverse [] []) := by
  have hcopy := copyQuery_eval (Encoding.encodeNat c).reverse v p
  have hrev := reverseWork_eval (Encoding.encodeNat c).reverse
    (Encoding.encodeNat c).reverse false false
  simp only [List.reverse_reverse, List.length_reverse] at hcopy hrev
  have hneg := negateWork_eval c (Encoding.encodeNat c).reverse false false
  have hout := reverseResult_eval (Encoding.encodeNat c).reverse
    (Encoding.encodeNat (SubexpFrontend.negateCode c)) false false
  have h := Eval.seq hcopy (Eval.seq hrev (Eval.seq hneg hout))
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  simp only [ steps]
  omega

theorem program_trace (c : ℕ) (v p : Bool) :
    Trace program (steps c)
      ((state v p (Encoding.encodeNat c).reverse [] [] []).withPC (some program.entry))
      ((state false false (Encoding.encodeNat c).reverse
        (Encoding.encodeNat (SubexpFrontend.negateCode c)).reverse [] []).withPC none) := by
  have h := compiled_halt_trace (command_eval c v p) 0 1
  have hs : steps c - 1 + 1 = steps c := by unfold steps; omega
  simpa only [hs, program] using h

theorem negateCode_le (c : ℕ) : SubexpFrontend.negateCode c ≤ c + 1 := by
  unfold SubexpFrontend.negateCode
  split <;> omega

theorem steps_le (c : ℕ) : steps c ≤ 29 * (Encoding.encodeNat c).length + 35 := by
  have hn := negateCode_le c
  have hs := SubexpNormalizeProgram.negateSteps_le c
  simp only [steps, Encoding.length_encodeNat]
  omega

end SubexponentialSAT.SubexpNegatedQueryProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SubexpTautologyProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.size_forCmd _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_equivalent _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_reverse _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_stacks _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_strict _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.NegatedCoreProgram.unitCode_encodeNat _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Actual encoded-clause tautology testing

The outer iterator reads unary literal records. For each literal, a concrete
program builds its opposite's query, copies the preserved clause, and runs the
proved encoded membership program. All data-dependent repetition is in those
finite programs and the record iterator.
-/

namespace SubexponentialSAT.SubexpTautologyProgram

open BitProgram StructuredCalls

theorem negateReg_injective : Function.Injective negateReg := by
  intro a b h
  exact Fin.ext (congrArg (fun i : Fin 10 => i.val) h)

theorem negateStack_injective : Function.Injective negateStack := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [negateStack]

private theorem embed_restricted {r s R S : ℕ}
    (reg : Fin r → Fin R) (stk : Fin s → Fin S)
    (hr : Function.Injective reg) (hs : Function.Injective stk)
    (frame : State R S) :
    embedState reg stk frame ⟨frame.regs ∘ reg, frame.stacks ∘ stk⟩ = frame := by
  cases frame with
  | mk regs stackValues =>
    unfold embedState
    congr 1
    · funext i
      by_cases h : ∃ j, reg j = i
      · obtain ⟨j, rfl⟩ := h
        exact hr.extend_apply _ _ _
      · exact Function.extend_apply' _ _ _ h
    · funext i
      by_cases h : ∃ j, stk j = i
      · obtain ⟨j, rfl⟩ := h
        exact hs.extend_apply _ _ _
      · exact Function.extend_apply' _ _ _ h

theorem negateQuery_eval (c : ℕ) (d : Data)
    (hq : d.stacks 7 = (Encoding.encodeNat c).reverse)
    (h1 : d.stacks 1 = []) (h5 : d.stacks 5 = []) (h6 : d.stacks 6 = []) :
    ∃ e : Data,
      Eval negateQuery (SubexpNegatedQueryProgram.steps c) d e ∧
      e.stacks 1 = (Encoding.encodeNat (SubexpFrontend.negateCode c)).reverse ∧
      e.stacks 0 = d.stacks 0 ∧ e.stacks 2 = d.stacks 2 ∧
      e.stacks 3 = d.stacks 3 ∧ e.stacks 4 = d.stacks 4 ∧
      e.stacks 5 = [] ∧ e.stacks 6 = [] ∧ e.stacks 7 = d.stacks 7 ∧
      e.regs 7 = d.regs 7 ∧ e.regs 8 = d.regs 8 ∧ e.regs 9 = d.regs 9 := by
  let a := SubexpNegatedQueryProgram.state (d.regs 0) (d.regs 1)
    (Encoding.encodeNat c).reverse [] [] []
  let b := SubexpNegatedQueryProgram.state false false (Encoding.encodeNat c).reverse
    (Encoding.encodeNat (SubexpFrontend.negateCode c)).reverse [] []
  have ha : a = ⟨d.regs ∘ negateReg, d.stacks ∘ negateStack⟩ := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i
      fin_cases i <;> rfl
    · funext i
      fin_cases i <;> simp [
        SubexpNegatedQueryProgram.slots, negateStack, hq, h1, h5, h6]
  let e := embedState negateReg negateStack d b
  have he := eval_call_lifted SubexpNegatedQueryProgram.program negateReg negateStack d
    negateReg_injective negateStack_injective
    (SubexpNegatedQueryProgram.program_trace c (d.regs 0) (d.regs 1))
  change Eval negateQuery (SubexpNegatedQueryProgram.steps c)
    (embedState negateReg negateStack d a) e at he
  rw [ha, embed_restricted _ _ negateReg_injective negateStack_injective] at he
  refine ⟨e, he, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact embedState_stack negateReg negateStack d b negateStack_injective 1
  · exact embedState_stack_frame negateReg negateStack d b 0 (by decide)
  · exact embedState_stack_frame negateReg negateStack d b 2 (by decide)
  · exact embedState_stack_frame negateReg negateStack d b 3 (by decide)
  · exact embedState_stack_frame negateReg negateStack d b 4 (by decide)
  · exact embedState_stack negateReg negateStack d b negateStack_injective 2
  · exact embedState_stack negateReg negateStack d b negateStack_injective 3
  · exact (embedState_stack negateReg negateStack d b negateStack_injective 0).trans hq.symm
  · exact embedState_register_frame negateReg negateStack d b 7 (by decide)
  · exact embedState_register_frame negateReg negateStack d b 8 (by decide)
  · exact embedState_register_frame negateReg negateStack d b 9 (by decide)

theorem encodedClause_records (C : List ℕ) :
    encodedClause C = Encoding.encodeList id (literalRecords C) := by
  induction C with
  | nil => rfl
  | cons c C ih => simpa [encodedClause, literalRecords, Encoding.encodeList] using ih

end SubexponentialSAT.SubexpTautologyProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SubexpNormalizationProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecPetalFamilyProgram.mapPayload_encodeClause _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.NegatedCoreProgram.unitCode_encodeNat _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!+# Fixed-control encoded CNF normalization

The common boundary uses stack 13 for the formula and empty work stacks.
Literal cleanup and tautology removal are lifted into that boundary here;
clause deduplication and strict-subset deletion use the same boundary.
-/

namespace SubexponentialSAT.SubexpNormalizationProgram

open BitProgram StructuredCalls

theorem clauseCode_fields (C : List ℕ) :
    ExecClauseRelationScan.encodeClause (C.map Encoding.encodeNat) =
      ExecCleanLiteralsProgram.clauseCode C := by
  induction C with
  | nil => rfl
  | cons c C ih =>
    simpa [ExecClauseRelationScan.encodeClause, ExecCleanLiteralsProgram.clauseCode,
      Encoding.encodeList] using ih

theorem formulaCode_fields (F : List (List ℕ)) :
    ExecClauseRelationScan.encodeFormula (bitFields F) = formulaCode F := by
  induction F with
  | nil => rfl
  | cons C F ih =>
    simpa [ExecClauseRelationScan.encodeFormula, bitFields, formulaCode,
      ExecCleanLiteralsProgram.formulaCode, Encoding.encodeList, clauseCode_fields] using ih

theorem removeSupersets_dedup (F : List (List ℕ)) :
    removeSupersets (ExecCNF.dedupClauses F) = ExecCNF.absorb F :=
  (ExecCNF.absorb_eq_filter_dedup F).symm

theorem dedup_length_le (F : List (List ℕ)) :
    (formulaCode (ExecCNF.dedupClauses F)).length ≤ (formulaCode F).length :=
  ExecCNF.length_encodeList_dedupClauses_le _ _

theorem dedupCall_eval (F : List (List ℕ)) (d : Data)
    (hsource : d.stacks 13 = formulaCode F) (hready : Ready d) :
    ∃ n ≤ 1200 * ((formulaCode F).length + 1) ^ 2, ∃ e : Data,
      Eval dedupCall n d e ∧ Ready e ∧
      e.stacks 13 = formulaCode (ExecCNF.dedupClauses F) := by
  obtain ⟨e, he, hout, n, hn, ht⟩ := ExecClauseDedupProgram.program_runsIn F d hsource hready
  exact ⟨n, hn, e, .call _ ht, he, hout⟩

theorem filtered_fields (F : List (List ℕ)) :
    ExecClauseFiltersProgram.filtered .strictSubset (bitFields F) (bitFields F) =
      bitFields (removeSupersets F) := by
  simp only [ExecClauseFiltersProgram.filtered, bitFields, removeSupersets,
    List.filter_map, List.any_map, Function.comp_def, ExecClauseRelationScan.test,
    ExecCNFCodeTransport.strictSubset_map Encoding.encodeNat Encoding.encodeNat_injective]

theorem removeSupersetsCall_eval (F : List (List ℕ)) (d : Data)
    (hsource : d.stacks 13 = formulaCode F) (hready : Ready d) :
    ∃ n ≤ 1000 * ((formulaCode F).length + 1) ^ 2, ∃ e : Data,
      Eval removeSupersetsCall n d e ∧ Ready e ∧
      e.stacks 13 = formulaCode (removeSupersets F) := by
  have hs : d.stacks 13 = ExecClauseRelationScan.encodeFormula (bitFields F) := by
    simpa only [formulaCode_fields] using hsource
  obtain ⟨e, he, hout, n, hn, ht⟩ :=
    ExecClauseFiltersProgram.selfFilter_runsIn .strictSubset (bitFields F) d hs hready
  rw [filtered_fields, formulaCode_fields] at hout
  rw [formulaCode_fields] at hn
  exact ⟨n, hn, e, .call _ ht, he, hout⟩

theorem absorb_eval (F : List (List ℕ)) (d : Data)
    (hsource : d.stacks 13 = formulaCode F) (hready : Ready d) :
    ∃ n ≤ 2200 * ((formulaCode F).length + 1) ^ 2, ∃ e : Data,
      Eval absorbCommand n d e ∧ Ready e ∧
      e.stacks 13 = formulaCode (ExecCNF.absorb F) := by
  obtain ⟨n, hn, a, hdup, ha, haout⟩ := dedupCall_eval F d hsource hready
  obtain ⟨m, hm, e, hfilter, he, heout⟩ :=
    removeSupersetsCall_eval (ExecCNF.dedupClauses F) a haout ha
  have hm' : m ≤ 1000 * ((formulaCode F).length + 1) ^ 2 :=
    hm.trans (Nat.mul_le_mul_left 1000
      (Nat.pow_le_pow_left (Nat.add_le_add_right (dedup_length_le F) 1) 2))
  refine ⟨n + m, by omega, e, hdup.seq hfilter, he, ?_⟩
  simpa only [removeSupersets_dedup] using heout

end SubexponentialSAT.SubexpNormalizationProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecCoreChildProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.size_forCmd _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecPetalFamilyProgram.mapPayload_encodeClause _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Actual encoded construction of the core child

The caller supplies a forward encoded core clause on stack 9, an encoded
selected family on stack 12, and the parent formula on stack 13. All other
stacks are empty. The program builds the core record, removes every clause
equivalent to a selected clause, restores record order, and calls the concrete
absorber. The result is on stack 13; every other stack is empty.

The finite program does not depend on any of its three input values. The
equivalence tests, framing, reversal, and absorption are actual bit programs.
-/

namespace SubexponentialSAT.ExecCoreChildProgram

open BitProgram StructuredCalls
open ExecClauseRelationScan (Clause Formula encodeClause encodeFormula)
open ExecClauseFiltersProgram


/-- Construct a singleton encoded list by moving and escaping the actual
core payload. Neither the payload nor its length appears in finite control. -/
theorem seedCore_eval (regs : Regs) (bits master source : List Bool) :
    Eval seedCore (8 * bits.length + 18)
      (state regs bits [] master source [] [])
      (state (seedRegs regs) [] [] master source
        (Encoding.encodeList id [bits]) []) := by
  let r := Function.update (reset regs) 0 false
  have hset : Eval (.base (.atom (.set 14 true))) 1
      (state r [] [] master source [false] bits.reverse)
      (state (Function.update r 14 true) [] [] master source [false] bits.reverse) :=
    .base (.atom _ _)
  have hemit := emit_eval (Function.update r 14 true) bits master source [false]
  simp only [Function.update_self, ite_true, if_true] at hemit
  have hfull := (transfer_from_query regs bits master source []).seq
    ((pushOutput_eval (reset regs) master source [] bits.reverse).seq (hset.seq hemit))
  have hcost : 3 * bits.length + 3 + (2 + (1 + (5 * bits.length + 11 + 1))) =
      8 * bits.length + 18 := by omega
  simpa only [seedCore, seedRegs, r, SubexpNormalizeProgram.emitIfSelectedSteps,
    ite_true, if_true, Encoding.encodeList, id_eq, hcost] using hfull

theorem encoded_append_length_le (xs ys : List (List Bool)) :
    (Encoding.encodeList id (xs ++ ys)).length ≤
      (Encoding.encodeList id xs).length + (Encoding.encodeList id ys).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, Encoding.length_encodeList_cons]
    omega

/-- This shared erasure block accepts any genuine encoded record accumulator.
Its bound counts the accumulator bits, even if none of the parent clauses is
retained. Every payload, including an empty payload, is copied by real loops. -/
theorem eraseWithAccumulator_eval (master F : Formula) (acc : List (List Bool)) (regs : Regs) :
    ∃ n ≤ 999 * ((encodeFormula master).length + (encodeFormula F).length +
        (Encoding.encodeList id acc).length + 1) ^ 2, ∃ rf : Regs,
      Eval eraseWithAccumulator n
        (state regs [] [] (encodeFormula master) (encodeFormula F)
          (Encoding.encodeList id acc) [])
        (state rf [] [] [] (Encoding.encodeList id
          (acc.reverse ++ formulaRecords (filtered .equivalent master F))) [] []) := by
  obtain ⟨n, hn, rf, hscan⟩ := filterScan_eval .equivalent master F acc regs
  let finalRegs := Function.update (reset rf) 0 false
  let records := (formulaRecords (filtered .equivalent master F)).reverse ++ acc
  obtain ⟨m, hm, hreverse⟩ := ExecClauseFilterReverse.reverse_eval records [] finalRegs
  change Eval ExecClauseFilterReverse.command m
    (state finalRegs [] [] [] (Encoding.encodeList id []) (Encoding.encodeList id records) [])
    (state (flags finalRegs false true false) [] [] []
      (Encoding.encodeList id (records.reverse ++ [])) [] []) at hreverse
  have hrecords : records.reverse ++ [] =
      acc.reverse ++ formulaRecords (filtered .equivalent master F) := by
    simp [records]
  rw [hrecords] at hreverse
  have hlength : (Encoding.encodeList id records).length ≤
      (encodeFormula F).length + (Encoding.encodeList id acc).length := by
    calc
      _ ≤ (Encoding.encodeList id (formulaRecords (filtered .equivalent master F)).reverse).length +
          (Encoding.encodeList id acc).length := encoded_append_length_le _ _
      _ = (encodeFormula (filtered .equivalent master F)).length +
          (Encoding.encodeList id acc).length := by rw [encoded_reverse_length, ← encodeFormula_records]
      _ ≤ _ := Nat.add_le_add_right (filtered_length_le .equivalent master F) _
  have hfull := hscan.seq
    ((clearMaster_eval rf (encodeFormula master) [] (Encoding.encodeList id records) []).seq
      ((pushSource_eval (reset rf) [] [] (Encoding.encodeList id records) []).seq hreverse))
  refine ⟨_, ?_, flags finalRegs false true false, hfull⟩
  nlinarith

theorem prepare_eval (master F : Formula) (H : Clause) (regs : Regs) :
    ∃ n ≤ 999 * (volume master F H) ^ 2, ∃ rf : Regs,
      Eval prepare n
        (state regs (encodeClause H) [] (encodeFormula master) (encodeFormula F) [] [])
        (state rf [] [] [] (encodeFormula (H :: filtered .equivalent master F)) [] []) := by
  obtain ⟨n, hn, rf, hscan⟩ := filterScan_eval .equivalent master F [encodeClause H]
    (seedRegs regs)
  let finalRegs := Function.update (reset rf) 0 false
  let records := (formulaRecords (filtered .equivalent master F)).reverse ++ [encodeClause H]
  obtain ⟨m, hm, hreverse⟩ := ExecClauseFilterReverse.reverse_eval records [] finalRegs
  have hrecords : records.reverse ++ [] =
      formulaRecords (H :: filtered .equivalent master F) := by
    simp [records, formulaRecords]
  change Eval ExecClauseFilterReverse.command m
    (state finalRegs [] [] [] (Encoding.encodeList id []) (Encoding.encodeList id records) [])
    (state (flags finalRegs false true false) [] [] []
      (Encoding.encodeList id (records.reverse ++ [])) [] []) at hreverse
  rw [hrecords, ← encodeFormula_records] at hreverse
  have hrecordLength : (Encoding.encodeList id records).length =
      (encodeFormula (H :: filtered .equivalent master F)).length := by
    have h := congrArg (fun xs => (Encoding.encodeList id xs).length) hrecords
    simpa only [List.append_nil, encoded_reverse_length, ← encodeFormula_records] using h
  rw [hrecordLength] at hm
  have hlength := filtered_length_le .equivalent master F
  have hfull := (seedCore_eval regs (encodeClause H) (encodeFormula master) (encodeFormula F)).seq
    (hscan.seq ((clearMaster_eval rf (encodeFormula master) [] (Encoding.encodeList id records) []).seq
      ((pushSource_eval (reset rf) [] [] (Encoding.encodeList id records) []).seq hreverse)))
  refine ⟨_, ?_, flags finalRegs false true false, hfull⟩
  simp only [encodeFormula, Encoding.length_encodeList_cons] at hm
  change m ≤ 10 * (2 * (encodeClause H).length + 2 +
    (encodeFormula (filtered .equivalent master F)).length) at hm
  dsimp [volume]
  nlinarith

theorem filtered_codes (selected F : List (List ℕ)) :
    filtered .equivalent (ExecClauseRelationScan.codeFormula selected)
      (ExecClauseRelationScan.codeFormula F) =
      ExecClauseRelationScan.codeFormula (ExecCNF.eraseClauses F selected) := by
  simp only [filtered, ExecClauseRelationScan.codeFormula, List.filter_map,
    List.any_map, Function.comp_def, ExecClauseRelationScan.test_codes,
    ExecClauseRelationScan.codeTest, ExecCNF.eraseClauses]
  congr 1
  apply congrArg (fun p : List ℕ → Bool => F.filter p)
  funext C
  apply congrArg Bool.not
  apply congrArg (fun p : List ℕ → Bool => selected.any p)
  funext D
  exact Bool.and_comm _ _

theorem prepare_codes_eval (F selected : List (List ℕ)) (H : List ℕ) (regs : Regs) :
    ∃ n ≤ 999 * (inputVolume F selected H) ^ 2, ∃ rf : Regs,
      Eval prepare n
        (state regs (clauseCode H) [] (formulaCode selected) (formulaCode F) [] [])
        (state rf [] [] [] (formulaCode (H :: ExecCNF.eraseClauses F selected)) [] []) := by
  obtain ⟨n, hn, rf, he⟩ := prepare_eval (ExecClauseRelationScan.codeFormula selected)
    (ExecClauseRelationScan.codeFormula F) (ExecClauseRelationScan.codeClause H) regs
  rw [filtered_codes] at he
  change Eval prepare n _ (state rf [] [] []
    (encodeFormula (ExecClauseRelationScan.codeFormula
      (H :: ExecCNF.eraseClauses F selected))) [] []) at he
  refine ⟨n, ?_, rf, ?_⟩
  · change n ≤ 999 * ((Encoding.encodeList (Encoding.encodeList Encoding.encodeNat) selected).length +
        (Encoding.encodeList (Encoding.encodeList Encoding.encodeNat) F).length +
        2 * (Encoding.encodeList Encoding.encodeNat H).length + 3) ^ 2
    simpa only [volume, ExecClauseRelationScan.encodeFormula_codes,
      ExecClauseRelationScan.encodeClause_codes] using hn
  · change Eval prepare n
      (state regs (Encoding.encodeList Encoding.encodeNat H) []
        (Encoding.encodeList (Encoding.encodeList Encoding.encodeNat) selected)
        (Encoding.encodeList (Encoding.encodeList Encoding.encodeNat) F) [] [])
      (state rf [] [] []
        (Encoding.encodeList (Encoding.encodeList Encoding.encodeNat)
          (H :: ExecCNF.eraseClauses F selected)) [] [])
    simpa only [ExecClauseRelationScan.encodeFormula_codes,
      ExecClauseRelationScan.encodeClause_codes] using he

theorem prepared_length_le (F selected : List (List ℕ)) (H : List ℕ) :
    (formulaCode (H :: ExecCNF.eraseClauses F selected)).length + 1 ≤
      inputVolume F selected H := by
  have h := Encoding.length_encodeList_filter_le clauseCode
    (fun C => !(selected.any fun D => ExecCNF.equivalent C D)) F
  change (formulaCode (ExecCNF.eraseClauses F selected)).length ≤ (formulaCode F).length at h
  change (Encoding.encodeList clauseCode (H :: ExecCNF.eraseClauses F selected)).length + 1 ≤ _
  rw [Encoding.length_encodeList_cons]
  change 2 * (clauseCode H).length + 2 +
    (formulaCode (ExecCNF.eraseClauses F selected)).length + 1 ≤ _
  unfold inputVolume
  omega

/-- The returned child adds at most the serialized core record to the parent
length. This is independent of list order and duplicate literal encodings. -/
theorem result_length_le (F selected : List (List ℕ)) (H : List ℕ) :
    (formulaCode (result F selected H)).length ≤
      (formulaCode F).length + 2 * (clauseCode H).length + 2 := by
  have hfilter := Encoding.length_encodeList_filter_le clauseCode
    (fun C => !(selected.any fun D => ExecCNF.equivalent C D)) F
  have habsorb := ExecCNF.length_encodeList_absorb_le clauseCode
    (H :: ExecCNF.eraseClauses F selected)
  change (formulaCode (ExecCNF.eraseClauses F selected)).length ≤ (formulaCode F).length at hfilter
  change (formulaCode (result F selected H)).length ≤
    (Encoding.encodeList clauseCode (H :: ExecCNF.eraseClauses F selected)).length at habsorb
  rw [Encoding.length_encodeList_cons] at habsorb
  change (formulaCode (result F selected H)).length ≤ 2 * (clauseCode H).length + 2 +
    (formulaCode (ExecCNF.eraseClauses F selected)).length at habsorb
  omega

theorem inputReady_eq_state (d : Data) (hready : InputReady d) :
    d = state d.regs (d.stacks 9) [] (d.stacks 12) (d.stacks 13) [] [] := by
  apply congrArg₂ StructuredProgram.State.mk rfl
  funext i
  by_cases h9 : i = 9
  · subst i; rfl
  by_cases h12 : i = 12
  · subst i; rfl
  by_cases h13 : i = 13
  · subst i; rfl
  rw [hready i h9 h12 h13]
  fin_cases i <;> simp_all []

/-- The complete source execution has no assumed semantic callback. It
consumes the core and selected family, returning the exact absorbed child. -/
theorem command_eval (F selected : List (List ℕ)) (H : List ℕ) (d : Data)
    (hcore : d.stacks 9 = clauseCode H) (hselected : d.stacks 12 = formulaCode selected)
    (hsource : d.stacks 13 = formulaCode F) (hready : InputReady d) :
    ∃ n ≤ 3200 * (inputVolume F selected H) ^ 2, ∃ e : Data,
      Eval command n d e ∧ SubexpNormalizationProgram.Ready e ∧
      e.stacks 13 = formulaCode (result F selected H) := by
  have hd : d = state d.regs (clauseCode H) [] (formulaCode selected) (formulaCode F) [] [] := by
    simpa only [hcore, hselected, hsource] using inputReady_eq_state d hready
  obtain ⟨n, hn, rf, hprep⟩ := prepare_codes_eval F selected H d.regs
  let a := state rf [] [] [] (formulaCode (H :: ExecCNF.eraseClauses F selected)) [] []
  obtain ⟨m, hm, e, habsorb, he, hout⟩ :=
    SubexpNormalizationProgram.absorb_eval (H :: ExecCNF.eraseClauses F selected)
      a rfl (state_ready _ _)
  have hm' : m ≤ 2200 * (inputVolume F selected H) ^ 2 :=
    hm.trans (Nat.mul_le_mul_left 2200 (Nat.pow_le_pow_left (prepared_length_le F selected H) 2))
  refine ⟨n + m, by omega, e, ?_, he, hout⟩
  rw [hd]
  exact hprep.seq habsorb

/-- Fixed finite code, with its final halt charged to the same quadratic
bound in the lengths of the three actual encoded inputs. -/
theorem program_runsIn (F selected : List (List ℕ)) (H : List ℕ) (d : Data)
    (hcore : d.stacks 9 = clauseCode H) (hselected : d.stacks 12 = formulaCode selected)
    (hsource : d.stacks 13 = formulaCode F) (hready : InputReady d) :
    ∃ e : Data, SubexpNormalizationProgram.Ready e ∧
      e.stacks 13 = formulaCode (result F selected H) ∧
      RunsIn program (3300 * (inputVolume F selected H) ^ 2)
        (d.withPC (some program.entry)) (e.withPC none) := by
  obtain ⟨n, hn, e, he, hr, ho⟩ := command_eval F selected H d hcore hselected hsource hready
  refine ⟨e, hr, ho, n + 1, ?_, compiled_halt_trace he 13 13⟩
  have hv : 0 < inputVolume F selected H := by unfold inputVolume; omega
  have hp := pow_pos hv 2
  omega

end SubexponentialSAT.ExecCoreChildProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ProgramStateFrames
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_stack_self _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_one _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_three _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_two _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_zero _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_equivalent _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_reverse _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_stacks _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_strict _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_found _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_payload _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_present _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_source _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_state _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_tag _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-! Reusable data projection and framing for genuine finite subroutine calls.
The projection/embedding functions specify states; executable code uses only
the fixed instruction-port relocation already proved by ProgramLinking. -/

namespace SubexponentialSAT.StructuredCalls

open SubexponentialSAT.BitProgram

@[simp] theorem embedState_project {r s R S : ℕ}
    (register : Fin r → Fin R) (stack : Fin s → Fin S) (d : State R S)
    (hr : Function.Injective register) (hs : Function.Injective stack) :
    embedState register stack d (projectState register stack d) = d := by
  apply embedState_eq_of_ports register stack d d _ hr hs
  · intro i; rfl
  · intro i hi; rfl
  · intro i; rfl
  · intro i hi; rfl

@[simp] theorem projectState_embed {r s R S : ℕ}
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (frame : State R S) (d : State r s)
    (hr : Function.Injective register) (hs : Function.Injective stack) :
    projectState register stack (embedState register stack frame d) = d := by
  apply congrArg₂ StructuredProgram.State.mk
  · funext i
    exact embedState_register register stack frame d hr i
  · funext i
    exact embedState_stack register stack frame d hs i

end SubexponentialSAT.StructuredCalls

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecBranchControllerSupport
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.size_forCmd _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseDFSRefinement.pendingBytes_cons _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-! Actual copying, child calls, and framed output for the two-child controller.
Ports 0--6 hold pending work, leaves, both outputs, parent, core, and selection.
Ports 7--22 are a reusable 16-stack child workspace. -/

namespace SubexponentialSAT.ExecBranchControllerSupport

open BitProgram StructuredCalls


theorem bankPort_injective : Function.Injective bankPort := fun _ _ h => bankPort_inj.mp h

theorem state_stacks (regs regs' : Regs) (front : Front) (bank : Bank) :
    (state regs front bank).stacks = (state regs' front bank).stacks := rfl

theorem state_update_bank (regs : Regs) (front : Front) (bank : Bank)
    (i : Fin 16) (bits : List Bool) :
    state regs front (Function.update bank i bits) =
      ⟨regs, Function.update (state regs front bank).stacks (bankPort i) bits⟩ := by
  apply congrArg₂ StructuredProgram.State.mk rfl
  funext j
  refine Fin.addCases (m := 7) (n := 16) (fun k => ?_) (fun k => ?_) j
  · change (state regs front (Function.update bank i bits)).stacks (frontPort k) =
      Function.update (state regs front bank).stacks (bankPort i) bits (frontPort k)
    simp
  · change (state regs front (Function.update bank i bits)).stacks (bankPort k) =
      Function.update (state regs front bank).stacks (bankPort i) bits (bankPort k)
    simp [Function.update_apply]

theorem state_update_front (regs : Regs) (front : Front) (bank : Bank)
    (i : Fin 7) (bits : List Bool) :
    state regs (Function.update front i bits) bank =
      ⟨regs, Function.update (state regs front bank).stacks (frontPort i) bits⟩ := by
  apply congrArg₂ StructuredProgram.State.mk rfl
  funext j
  refine Fin.addCases (m := 7) (n := 16) (fun k => ?_) (fun k => ?_) j
  · change (state regs (Function.update front i bits) bank).stacks (frontPort k) =
      Function.update (state regs front bank).stacks (frontPort i) bits (frontPort k)
    simp [Function.update_apply]
  · change (state regs (Function.update front i bits) bank).stacks (bankPort k) =
      Function.update (state regs front bank).stacks (frontPort i) bits (bankPort k)
    simp []

@[simp] theorem reset_reset (regs : Regs) : reset (reset regs) = reset regs :=
  StackRoutines.readRegs_reset _ _ _ _

theorem copyInto_eval (src : Fin 7) (dst tmp : Fin 16) (regs : Regs)
    (front : Front) (bank : Bank) (hne : tmp ≠ dst)
    (hdst : bank dst = []) (htmp : bank tmp = []) :
    Eval (copyInto src dst tmp) (7 * (front src).length + 5)
      (state regs front bank)
      (state (reset regs) front (Function.update bank dst (front src))) := by
  have h := ListRegisterProgram.copy_run (frontPort src) (bankPort dst) (bankPort tmp)
    (0 : Fin 15) 1 (front_ne_bank _ _) (front_ne_bank _ _)
    (fun h => hne (bankPort_inj.mp h)) (by decide)
    regs (state regs front bank).stacks (by simpa using htmp)
  rw [state_update_bank]
  apply Eval.call
  simpa [ListRegisterProgram.Run, StructuredProgram.State.withPC,
    StackRoutines.copyStacks, hdst, reset, state_front, state_bank,
    state_stacks regs (reset regs)] using h

theorem load_eval (regs : Regs) (front : Front) :
    Eval load (loadCost front) (idle regs front)
      (state (reset regs) front (loaded (reset regs) front).stacks) := by
  let b1 : Bank := Function.update emptyBank 9 (front 5)
  let b2 : Bank := Function.update b1 12 (front 6)
  let b3 : Bank := Function.update b2 13 (front 4)
  have h1 := copyInto_eval 5 9 0 regs front emptyBank (by decide) rfl rfl
  have h2 := copyInto_eval 6 12 0 (reset regs) front b1 (by decide)
    (by simp [b1, emptyBank]) (by simp [b1, emptyBank])
  have h3 := copyInto_eval 4 13 0 (reset (reset regs)) front b2 (by decide)
    (by simp [b2, b1, emptyBank]) (by simp [b2, b1, emptyBank])
  have hb : b3 = (loaded (reset regs) front).stacks := by
    funext i
    fin_cases i <;> simp [b3, b2, b1, emptyBank, loaded, ExecClauseFiltersProgram.state]
  have h := h1.seq (h2.seq h3)
  change Eval load _ (idle regs front) (state _ front b3) at h
  rw [hb, reset_reset, reset_reset] at h
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  unfold loadCost
  omega

theorem embed_child (frameRegs : Regs) (front : Front) (frameBank : Bank)
    (child : State 15 16) :
    embedState id bankPort (state frameRegs front frameBank) child =
      state child.regs front child.stacks := by
  apply embedState_eq_of_ports id bankPort _ _ _ Function.injective_id bankPort_injective
  · intro i; rfl
  · intro i hi; exact (hi ⟨i, rfl⟩).elim
  · intro i; simp
  · intro i
    refine Fin.addCases (m := 7) (n := 16) (fun j hi => ?_) (fun j hi => ?_) i
    · exact (state_front child.regs front child.stacks j).trans
        (state_front frameRegs front frameBank j).symm
    · exact (hi ⟨j, rfl⟩).elim

theorem callChild_eval {l : ℕ} (p : Program 15 16 l) (front : Front)
    {n : ℕ} {a b : State 15 16}
    (h : Trace p n (a.withPC (some p.entry)) (b.withPC none)) :
    Eval (callChild p) n (state a.regs front a.stacks) (state b.regs front b.stacks) := by
  have he := eval_call_lifted p id bankPort (state a.regs front a.stacks)
    Function.injective_id bankPort_injective h
  simpa only [embed_child, callChild] using he

theorem emitReg_injective : Function.Injective emitReg := Fin.castAdd_injective 3 12
theorem emitPort_injective (i : Fin 2) : Function.Injective (emitPort i) := by
  fin_cases i <;> decide

theorem emitInto_eval (i : Fin 2) (bits : List Bool) (d : Data)
    (hpayload : d.stacks (bankPort 0) = bits.reverse) :
    Eval (emitInto i) (5 * bits.length + 7) d (emitAfter i bits d) := by
  let a := SubexpNormalizeProgram.filterState (d.regs 0) (d.regs 1) (d.regs 2)
    (d.stacks (frontPort 0)) (d.stacks (frontPort 1))
    (d.stacks (frontPort (outputPort i))) bits.reverse
  let b := SubexpNormalizeProgram.filterState true false (d.regs 2)
    (d.stacks (frontPort 0)) (d.stacks (frontPort 1))
    (ExecWorklistProgram.record bits ++ d.stacks (frontPort (outputPort i))) []
  have ha : embedState emitReg (emitPort i) d a = d := by
    apply embedState_eq_of_ports _ _ _ _ _ emitReg_injective (emitPort_injective i)
    · intro j; fin_cases j <;> rfl
    · intro j hj; rfl
    · intro j; fin_cases j <;> simp [a, emitPort, SubexpNormalizeProgram.filterState,
        SubexpPostfixControl.quadruple, hpayload]
    · intro j hj; rfl
  have hb : embedState emitReg (emitPort i) d b = emitAfter i bits d := by
    apply embedState_eq_of_ports _ _ _ _ _ emitReg_injective (emitPort_injective i)
    · intro j
      fin_cases j <;> simp [b, emitReg, emitAfter, emittedRegs, SubexpNormalizeProgram.filterState,
        SubexpPostfixControl.triple]
    · intro j hj
      have h0 : j ≠ 0 := fun h => hj ⟨0, h.symm⟩
      have h1 : j ≠ 1 := fun h => hj ⟨1, h.symm⟩
      simp [emitAfter, emittedRegs, h0, h1]
    · intro j
      fin_cases j <;> simp [b, emitPort, emitAfter, SubexpNormalizeProgram.filterState,
        SubexpPostfixControl.quadruple, Ne.symm (outputPort_ne_zero i), Ne.symm (outputPort_ne_one i)]
    · intro j hj
      have ho : j ≠ frontPort (outputPort i) := fun h => hj ⟨2, h.symm⟩
      have hp : j ≠ bankPort 0 := fun h => hj ⟨3, h.symm⟩
      simp [emitAfter, ho, hp]
  have ht := SubexpNormalizeProgram.emitRecord_trace bits
    (d.stacks (frontPort 0)) (d.stacks (frontPort 1))
    (d.stacks (frontPort (outputPort i))) (d.regs 0) (d.regs 1) (d.regs 2)
  have he := eval_call_lifted SubexpNormalizeProgram.emitRecordProgram emitReg (emitPort i) d
    emitReg_injective (emitPort_injective i) ht
  change Eval (emitInto i) _ (embedState emitReg (emitPort i) d a)
    (embedState emitReg (emitPort i) d b) at he
  simpa only [ha, hb] using he

theorem toPayload_eval (regs : Regs) (front : Front) (bits : List Bool) :
    Eval toPayload (3 * bits.length + 3)
      (state regs front (wordBank 13 bits))
      (state (reset regs) front (wordBank 0 bits.reverse)) := by
  let d := state regs front (wordBank 13 bits)
  have hs : StackRoutines.transferStacks (bankPort 13) (bankPort 0) d.stacks =
      (state (reset regs) front (wordBank 0 bits.reverse)).stacks := by
    funext j
    refine Fin.addCases (m := 7) (n := 16) (fun k => ?_) (fun k => ?_) j
    · change StackRoutines.transferStacks (bankPort 13) (bankPort 0) d.stacks (frontPort k) =
        (state (reset regs) front (wordBank 0 bits.reverse)).stacks (frontPort k)
      simp [StackRoutines.transferStacks, d, wordBank, emptyBank]
    · change StackRoutines.transferStacks (bankPort 13) (bankPort 0) d.stacks (bankPort k) =
        (state (reset regs) front (wordBank 0 bits.reverse)).stacks (bankPort k)
      fin_cases k <;> simp [StackRoutines.transferStacks, d, wordBank, emptyBank]
  have h := ListRegisterProgram.transfer_run (bankPort 13) (bankPort 0) (0 : Fin 15) 1
    (by decide) (by decide) regs d.stacks
  rw [state_bank] at h
  rw [hs] at h
  apply Eval.call
  simpa [ListRegisterProgram.Run, StructuredProgram.State.withPC, d, wordBank,
    emptyBank, reset, state_regs] using h

theorem frameChild_eval (i : Fin 2) (regs : Regs) (front : Front) (bits : List Bool) :
    Eval (frameChild i) (8 * bits.length + 10)
      (state regs front (wordBank 13 bits))
      (idle (emittedRegs (reset regs)) (Function.update front (outputPort i)
        (ExecWorklistProgram.record bits ++ front (outputPort i)))) := by
  let d := state (reset regs) front (wordBank 0 bits.reverse)
  have he := emitInto_eval i bits d (by simp [d, wordBank])
  have hfinal : emitAfter i bits d =
      idle (emittedRegs (reset regs)) (Function.update front (outputPort i)
        (ExecWorklistProgram.record bits ++ front (outputPort i))) := by
    apply congrArg₂ StructuredProgram.State.mk rfl
    funext j
    refine Fin.addCases (m := 7) (n := 16) (fun k => ?_) (fun k => ?_) j
    · change (emitAfter i bits d).stacks (frontPort k) =
        (idle (emittedRegs (reset regs)) (Function.update front (outputPort i)
          (ExecWorklistProgram.record bits ++ front (outputPort i)))).stacks (frontPort k)
      simp [emitAfter, d, idle, Function.update_apply]
    · change (emitAfter i bits d).stacks (bankPort k) =
        (idle (emittedRegs (reset regs)) (Function.update front (outputPort i)
          (ExecWorklistProgram.record bits ++ front (outputPort i)))).stacks (bankPort k)
      by_cases hk : k = 0 <;> simp [emitAfter, d, idle, wordBank, emptyBank, hk]
  rw [hfinal] at he
  have h := (toPayload_eval regs front bits).seq he
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  omega

/-- Compose a measured execution of a concrete child table with the actual
input copies and frame writer. This lemma only links real instruction traces. -/
theorem buildChild_eval {l : ℕ} (p : Program 15 16 l) (i : Fin 2)
    (regs : Regs) (front : Front) (bits : List Bool) (rf : Regs) {n : ℕ}
    (h : Trace p n ((loaded (reset regs) front).withPC (some p.entry))
      ((ExecClauseFiltersProgram.state rf [] [] [] bits [] []).withPC none)) :
    Eval (buildChild p i) (loadCost front + (n + (8 * bits.length + 10)))
      (idle regs front)
      (idle (emittedRegs (reset rf)) (Function.update front (outputPort i)
        (ExecWorklistProgram.record bits ++ front (outputPort i)))) := by
  have hc := callChild_eval p front h
  have hbank : (ExecClauseFiltersProgram.state rf [] [] [] bits [] []).stacks =
      wordBank 13 bits := by
    funext j
    fin_cases j <;> simp [ExecClauseFiltersProgram.state, wordBank, emptyBank]
  rw [hbank] at hc
  exact (load_eval regs front).seq (hc.seq (frameChild_eval i rf front bits))

theorem clearFront_eval (i : Fin 7) (regs : Regs) (front : Front) :
    Eval (clearFront i) (2 * (front i).length + 3) (idle regs front)
      (idle (reset regs) (Function.update front i [])) := by
  have h := ListRegisterProgram.clear_run (frontPort i) (0 : Fin 15) 1 regs (idle regs front).stacks
  rw [show (idle regs front).stacks (frontPort i) = front i by simp [idle]] at h
  change Eval _ _ _ (state (reset regs) (Function.update front i []) emptyBank)
  rw [state_update_front]
  apply Eval.call
  simpa [ListRegisterProgram.Run, StructuredProgram.State.withPC, StackRoutines.clearStacks,
    reset, idle, state_regs, state_stacks regs (reset regs)] using h

theorem cleanInputs_eval (regs : Regs) (front : Front) :
    Eval cleanInputs (2 * ((front 4).length + (front 5).length + (front 6).length) + 9)
      (idle regs front) (idle (reset regs) (cleanFront front)) := by
  have h1 := clearFront_eval 4 regs front
  have h2 := clearFront_eval 5 (reset regs) (Function.update front 4 [])
  have h3 := clearFront_eval 6 (reset (reset regs)) (Function.update (Function.update front 4 []) 5 [])
  have h := h1.seq (h2.seq h3)
  simp only [Function.update_of_ne (by decide : (5 : Fin 7) ≠ 4),
    Function.update_of_ne (by decide : (6 : Fin 7) ≠ 5),
    Function.update_of_ne (by decide : (6 : Fin 7) ≠ 4), reset_reset] at h
  convert h using 1
  · omega
  · rfl

end SubexponentialSAT.ExecBranchControllerSupport

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecPetalProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.size_forCmd _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_equivalent _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_reverse _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_stacks _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_strict _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecPetalFamilyProgram.mapPayload_encodeClause _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.embedState_project _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.projectState_embed _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-! Actual stable subtraction of a core from an encoded clause. Membership
tests, core copies, record emission, and order restoration use finite code. -/
namespace SubexponentialSAT.ExecPetalProgram
open BitProgram StructuredCalls

theorem lowStack_injective : Function.Injective lowStack := Fin.castAdd_injective 8 1

private theorem embed_small_state (frameRegs regs : Regs)
    (source₀ query₀ output₀ target₀ source query output target core : List Bool) :
    embedState id lowStack (state frameRegs source₀ query₀ output₀ target₀ core)
      (smallState regs source query output target) = state regs source query output target core := by
  apply embedState_eq_of_ports id lowStack _ _ _ Function.injective_id lowStack_injective
  · intro i; rfl
  · intro i hi; exact (hi ⟨i, rfl⟩).elim
  · intro i; fin_cases i <;> rfl
  · intro i hi
    have hlo : 8 ≤ i.val := by
      by_contra h
      have hil : i.val < 8 := by omega
      exact hi ⟨⟨i.val, hil⟩, Fin.ext rfl⟩
    fin_cases i <;> simp_all [state]

theorem probe_eval (bits : List Bool) (H : List (List Bool)) (regs : Regs)
    (source output : List Bool) :
    ∃ n ≤ (20 * bits.length + 32) * (Encoding.encodeList id H).length + 10,
      ∃ rf : Regs, rf 4 = decide (bits ∈ H) ∧
      Eval probe n (smallState regs source bits.reverse output (Encoding.encodeList id H))
        (smallState rf source bits.reverse output []) := by
  let d := smallState regs source bits.reverse output (Encoding.encodeList id H)
  obtain ⟨n, hn, e, he, ha, hs, hp, hq, hc, ht, h0, h2, h7, hreg7, hreg8, hreg9⟩ :=
    ExecCNFSubset.memberCall_eval bits H d rfl rfl rfl rfl rfl
  let result := ExecCNFSubset.cleared 4 (ExecCNFSubset.cleared 3 e)
  have hresult : result = smallState result.regs source bits.reverse output [] := by
    apply congrArg₂ StructuredProgram.State.mk rfl
    funext i
    fin_cases i <;>
      simp [ smallState, StackRoutines.clearStacks,
        h0, h2, h7, hq, hc, ht, d]
  have hcost : (2 * ((ExecCNFSubset.cleared 3 e).stacks 4).length + 3) = 5 := by
    simp [ StackRoutines.clearStacks, hp]
  have hfull := he.seq ((ExecCNFSubset.clear_eval 3 e).seq
    (ExecCNFSubset.clear_eval 4 (ExecCNFSubset.cleared 3 e)))
  rw [hcost] at hfull
  change Eval probe _ d result at hfull
  rw [hresult] at hfull
  refine ⟨n + ((2 * (e.stacks 3).length + 3) + 5), ?_, result.regs, ?_, hfull⟩
  · nlinarith
  · simpa [result, ExecCNFSubset.cleared, readRegs] using ha

theorem wideProbe_eval (bits : List Bool) (H : List (List Bool)) (regs : Regs)
    (source output core : List Bool) :
    ∃ n ≤ (20 * bits.length + 32) * (Encoding.encodeList id H).length + 11,
      ∃ rf : Regs, rf 4 = decide (bits ∈ H) ∧
      Eval wideProbe n (state regs source bits.reverse output (Encoding.encodeList id H) core)
        (state rf source bits.reverse output [] core) := by
  obtain ⟨n, hn, rf, hr, he⟩ := probe_eval bits H regs source output
  have h := eval_call_lifted probeProgram id lowStack
    (state regs source bits.reverse output (Encoding.encodeList id H) core)
    Function.injective_id lowStack_injective (compiled_halt_trace he 3 4)
  rw [embed_small_state, embed_small_state] at h
  exact ⟨n + 1, by omega, rf, hr, h⟩

theorem copyCore_eval (regs : Regs) (source query output core : List Bool) :
    Eval copyCore (7 * core.length + 5)
      (state regs source query output [] core)
      (state (readRegs regs 0 1 none) source query output core core) := by
  have h := ListRegisterProgram.copy_run (r := 10) (s := 9) 8 3 7 0 1
    (by decide) (by decide) (by decide) (by decide) regs
    (state regs source query output [] core).stacks rfl
  have hs : StackRoutines.copyStacks 8 3 (state regs source query output [] core).stacks =
      (state (readRegs regs 0 1 none) source query output core core).stacks := by
    funext i
    fin_cases i <;> simp [state, StackRoutines.copyStacks]
  rw [hs] at h
  apply Eval.call
  simpa [ListRegisterProgram.Run, StructuredProgram.State.withPC, state] using h

theorem emit_eval (selected : Bool) (bits : List Bool) (regs : Regs)
    (source output core : List Bool) (hr : regs 9 = selected) :
    ∃ rf : Regs, rf 7 = false ∧ rf 8 = true ∧ rf 9 = false ∧
      Eval emit (SubexpNormalizeProgram.emitIfSelectedSteps selected bits + 1)
        (state regs source bits.reverse output [] core)
        (state rf source []
          (if selected then true :: (Encoding.frame bits ++ output) else output) [] core) := by
  let d := smallState regs source bits.reverse output []
  obtain ⟨e, he, h0, h1, h2, h3, h4, h5, h6, h7, hr7, hr8, hr9⟩ :=
    ExecLiteralDedupProgram.emitCall_eval selected bits d rfl hr
  have heq : e = smallState e.regs source []
      (if selected then true :: (Encoding.frame bits ++ output) else output) [] := by
    apply congrArg₂ StructuredProgram.State.mk rfl
    funext i
    fin_cases i <;> simp [smallState, h0, h1, h2, h3, h4, h5, h6, h7, d]
  have ht : Trace ExecLiteralDedupProgram.emitProgram
      (SubexpNormalizeProgram.emitIfSelectedSteps selected bits + 1)
      (d.withPC (some ExecLiteralDedupProgram.emitProgram.entry)) (e.withPC none) := by
    cases he with
    | call _ h => exact h
  rw [heq] at ht
  have h := eval_call_lifted ExecLiteralDedupProgram.emitProgram id lowStack
    (state regs source bits.reverse output [] core) Function.injective_id lowStack_injective ht
  change Eval emit _ (embedState id lowStack _ (smallState regs source bits.reverse output [])) _ at h
  rw [embed_small_state, embed_small_state] at h
  exact ⟨e.regs, hr7, hr8, hr9, h⟩

theorem callback_eval (bits : List Bool) (H : List (List Bool)) (regs : Regs)
    (source output : List Bool) :
    ∃ n ≤ callbackCost H bits, ∃ rf : Regs,
      rf 7 = false ∧ rf 8 = true ∧ rf 9 = false ∧
      Eval callback n (state regs source bits.reverse output [] (Encoding.encodeList id H))
        (state rf source []
          (if bits ∈ H then output else true :: (Encoding.frame bits ++ output))
          [] (Encoding.encodeList id H)) := by
  obtain ⟨n, hn, rf, hr, he⟩ := wideProbe_eval bits H (readRegs regs 0 1 none)
    source output (Encoding.encodeList id H)
  let selected := Function.update rf 9 (!(rf 4))
  have hs : selected 9 = !(decide (bits ∈ H)) := by simp [selected, hr]
  obtain ⟨final, hf7, hf8, hf9, hf⟩ := emit_eval (!(decide (bits ∈ H))) bits selected
    source output (Encoding.encodeList id H) hs
  have hselect : Eval (RecordPrograms.atom (.bnot 9 4)) 1
      (state rf source bits.reverse output [] (Encoding.encodeList id H))
      (state selected source bits.reverse output [] (Encoding.encodeList id H)) :=
    .base (.atom _ _)
  have hfull := (copyCore_eval regs source bits.reverse output (Encoding.encodeList id H)).seq
    (he.seq (hselect.seq hf))
  have hcost := SubexpNormalizeProgram.emitIfSelected_steps_le (!(decide (bits ∈ H))) bits
  refine ⟨(7 * (Encoding.encodeList id H).length + 5) +
    (n + (1 + (SubexpNormalizeProgram.emitIfSelectedSteps (!(decide (bits ∈ H))) bits + 1))),
    ?_, final, hf7, hf8, hf9, ?_⟩
  · dsimp [callbackCost]
    nlinarith
  · simpa using hfull

end SubexponentialSAT.ExecPetalProgram
namespace SubexponentialSAT.ExecPetalProgram
open BitProgram StructuredCalls

theorem record_state (regs : Regs) (src query output target core tail bits : List Bool)
    (v p f : Bool) :
    RecordPrograms.state ports (state regs src query output target core) v p f tail bits =
      state (flags regs v p f) tail bits output target core := by
  apply congrArg₂ StructuredProgram.State.mk rfl
  funext i
  fin_cases i <;> simp [ ports, state]

theorem state_invariant (H : List (List Bool)) (regs : Regs) (source output payload : List Bool) :
    invariant H (state regs source payload output [] (Encoding.encodeList id H)) :=
  ⟨regs, source, output, payload, rfl⟩

theorem result_eq_filter_keep (C H : List (List Bool)) :
    result C H = C.filter (keep H) := by
  unfold result
  apply List.filter_congr
  intro x hx
  simp [keep]

theorem result_encoded_length_le {α : Type*} [DecidableEq α]
    (enc : α → List Bool) (C H : List α) :
    (Encoding.encodeList enc (result C H)).length ≤ (Encoding.encodeList enc C).length :=
  Encoding.length_encodeList_filter_le enc _ C

theorem callback_contract (H : List (List Bool)) :
    RecordPrograms.CallbackContractWith ports callback (fun _ => false) (callbackCost H)
      (invariant H) (SubexpNormalizeProgram.FilterEffect 2 (keep H)) := by
  intro bits tail base hbase
  obtain ⟨regs, source, output, payload, rfl⟩ := hbase
  obtain ⟨n, hn, rf, h7, h8, h9, he⟩ :=
    callback_eval bits H (flags regs false true false) tail output
  let newOutput := if bits ∈ H then output else true :: (Encoding.frame bits ++ output)
  let next := state rf [] [] newOutput [] (Encoding.encodeList id H)
  have hflags : flags rf false true false = rf := by
    simpa only [h7, h8, h9] using flags_self rf
  refine ⟨n, next, hn, state_invariant _ _ _ _ _, ?_, ?_⟩
  · simp [SubexpNormalizeProgram.FilterEffect, keep, next, newOutput, state]
  · simpa only [next, record_state, hflags] using he

theorem budget_le (C H : List (List Bool)) :
    3 + RecordPrograms.budget (callbackCost H) C ≤
      80 * ((Encoding.encodeList id H).length + 1) * ((Encoding.encodeList id C).length + 1) := by
  induction C with
  | nil => simp [RecordPrograms.budget, Encoding.encodeList]; omega
  | cons x xs ih =>
    simp only [RecordPrograms.budget, callbackCost, Encoding.length_encodeList_cons, id_eq]
    nlinarith

theorem scan_eval (C H acc : List (List Bool)) (regs : Regs) :
    ∃ n ≤ 80 * ((Encoding.encodeList id H).length + 1) *
        ((Encoding.encodeList id C).length + 1), ∃ rf : Regs,
      Eval scan n
        (state regs (Encoding.encodeList id C) [] (Encoding.encodeList id acc) []
          (Encoding.encodeList id H))
        (state rf [] [] (Encoding.encodeList id ((result C H).reverse ++ acc)) []
          (Encoding.encodeList id H)) := by
  let d := state regs (Encoding.encodeList id C) [] (Encoding.encodeList id acc) []
    (Encoding.encodeList id H)
  obtain ⟨n, next, hn, hnext, hout, he⟩ := SubexpNormalizeProgram.filter_iterate_run
    ports callback (keep H) (callbackCost H) (invariant H) 2 (by decide) (by decide)
    (callback_contract H) C acc [] d (state_invariant _ _ _ _ _) rfl
    (regs 7) (regs 8) (regs 9)
  obtain ⟨rf, source, output, payload, rfl⟩ := hnext
  have hout' : output = Encoding.encodeList id ((result C H).reverse ++ acc) := by
    simpa [RecordPrograms.state, ports, state, result_eq_filter_keep] using hout
  refine ⟨n, hn.trans (budget_le C H), flags rf false true false, ?_⟩
  simpa only [d, record_state, flags_self, List.append_nil, hout'] using he

theorem reverse_eval (records acc : List (List Bool)) (regs : Regs) (core : List Bool) :
    ∃ n ≤ 10 * (Encoding.encodeList id records).length, ∃ rf : Regs,
      Eval reverseCall n
        (state regs (Encoding.encodeList id acc) [] (Encoding.encodeList id records) [] core)
        (state rf (Encoding.encodeList id (records.reverse ++ acc)) [] [] [] core) := by
  let d := smallState regs (Encoding.encodeList id acc) [] (Encoding.encodeList id records) []
  obtain ⟨n, hn, e, he, h0, h1, h2, h3, h4, h5, h6, h7⟩ :=
    ExecLiteralDedupProgram.reverseCall_eval records acc d rfl rfl rfl
  have heq : e = smallState e.regs (Encoding.encodeList id (records.reverse ++ acc)) [] [] [] := by
    apply congrArg₂ StructuredProgram.State.mk rfl
    funext i
    fin_cases i <;> simp [smallState, h0, h1, h2, h3, h4, h5, h6, h7, d]
  have ht : Trace ExecLiteralDedupProgram.reverseProgram n
      (d.withPC (some ExecLiteralDedupProgram.reverseProgram.entry)) (e.withPC none) := by
    cases he with
    | call _ h => exact h
  rw [heq] at ht
  have h := eval_call_lifted ExecLiteralDedupProgram.reverseProgram id lowStack
    (state regs (Encoding.encodeList id acc) [] (Encoding.encodeList id records) [] core)
    Function.injective_id lowStack_injective ht
  change Eval reverseCall n (embedState id lowStack _
    (smallState regs (Encoding.encodeList id acc) [] (Encoding.encodeList id records) [])) _ at h
  rw [embed_small_state, embed_small_state] at h
  exact ⟨n, hn, e.regs, h⟩

theorem pushFalse_eval (port : Fin 9) (d : Data) : Eval (pushFalse port) 2 d (pushed port d) := by
  have h := Eval.seq
    (Eval.base (StructuredProgram.Eval.atom (StructuredProgram.Atom.set (r := 10) (s := 9) 0 false) d))
    (Eval.base (StructuredProgram.Eval.atom (StructuredProgram.Atom.push (r := 10) (s := 9) port 0)
      ((StructuredProgram.Atom.set 0 false).eval d)))
  exact h

theorem pushOutput_eval (regs : Regs) (source output core : List Bool) :
    Eval (pushFalse 2) 2 (state regs source [] output [] core)
      (state (Function.update regs 0 false) source [] (false :: output) [] core) := by
  have h := pushFalse_eval 2 (state regs source [] output [] core)
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  apply congrArg₂ StructuredProgram.State.mk rfl
  funext i
  fin_cases i <;> simp [ state]

theorem pushSource_eval (regs : Regs) (source output core : List Bool) :
    Eval (pushFalse 0) 2 (state regs source [] output [] core)
      (state (Function.update regs 0 false) (false :: source) [] output [] core) := by
  have h := pushFalse_eval 0 (state regs source [] output [] core)
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  apply congrArg₂ StructuredProgram.State.mk rfl
  funext i
  fin_cases i <;> simp [ state]

theorem command_eval (C H : List (List Bool)) (regs : Regs) :
    ∃ n ≤ 100 * ((Encoding.encodeList id H).length + 1) *
        ((Encoding.encodeList id C).length + 1), ∃ rf : Regs,
      Eval command n (state regs (Encoding.encodeList id C) [] [] [] (Encoding.encodeList id H))
        (state rf (Encoding.encodeList id (result C H)) [] [] [] (Encoding.encodeList id H)) := by
  obtain ⟨n, hn, rf, hs⟩ := scan_eval C H [] (Function.update regs 0 false)
  simp only [List.append_nil] at hs
  obtain ⟨m, hm, final, hr⟩ := reverse_eval (result C H).reverse []
    (Function.update rf 0 false) (Encoding.encodeList id H)
  simp only [List.reverse_reverse, List.append_nil] at hr
  rw [ExecLiteralDedupProgram.encoded_reverse_length] at hm
  have hlen : (Encoding.encodeList id (result C H)).length ≤
      (Encoding.encodeList id C).length := result_encoded_length_le id C H
  refine ⟨2 + (n + (2 + m)), ?_, final, ?_⟩
  · nlinarith
  · exact (pushOutput_eval regs (Encoding.encodeList id C) [] (Encoding.encodeList id H)).seq
      (hs.seq ((pushSource_eval rf [] (Encoding.encodeList id (result C H).reverse)
        (Encoding.encodeList id H)).seq hr))

theorem program_runsIn (C H : List (List Bool)) (regs : Regs) :
    ∃ rf : Regs, RunsIn program
      (101 * ((Encoding.encodeList id H).length + 1) * ((Encoding.encodeList id C).length + 1))
      ((state regs (Encoding.encodeList id C) [] [] [] (Encoding.encodeList id H)).withPC
        (some program.entry))
      ((state rf (Encoding.encodeList id (result C H)) [] [] [] (Encoding.encodeList id H)).withPC none) := by
  obtain ⟨n, hn, rf, he⟩ := command_eval C H regs
  exact ⟨rf, n + 1, by nlinarith, compiled_halt_trace he 0 0⟩

end SubexponentialSAT.ExecPetalProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecPetalFamilyProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.size_forCmd _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.Filter.unread_false _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.embedState_project _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.projectState_embed _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

namespace SubexponentialSAT.ExecPetalFamilyProgram
open BitProgram StructuredCalls
open ExecClauseRelationScan (Clause Formula encodeClause encodeFormula)

theorem bankReg_injective : Function.Injective bankReg := Fin.castAdd_injective 10 3
theorem bankStack_injective : Function.Injective bankStack := by
  intro i j h
  apply Fin.ext
  have := congrArg Fin.val h
  simp only [bankStack, Fin.val_natAdd] at this
  omega

theorem petalCall_eval (C H : Clause) (regs : Regs) (source payload output : List Bool) :
    ∃ n ≤ 101 * ((encodeClause H).length + 1) * ((encodeClause C).length + 1),
      ∃ rf : Regs, Eval petalCall n
        (state regs source payload output (encodeClause C) (encodeClause H))
        (state rf source payload output (encodeClause (ExecPetalProgram.result C H)) (encodeClause H)) := by
  let d := state regs source payload output (encodeClause C) (encodeClause H)
  obtain ⟨rf, n, hn, ht⟩ := ExecPetalProgram.program_runsIn C H (regs ∘ bankReg)
  let a := ExecPetalProgram.state (regs ∘ bankReg) (encodeClause C) [] [] [] (encodeClause H)
  let b := ExecPetalProgram.state rf (encodeClause (ExecPetalProgram.result C H)) [] [] [] (encodeClause H)
  have hstart : embedState bankReg bankStack d a = d := by
    apply embedState_eq_of_ports _ _ _ _ _ bankReg_injective bankStack_injective
    · intro i; rfl
    · intro i hi; rfl
    · intro i; fin_cases i <;> rfl
    · intro i hi; rfl
  have he := eval_call_lifted ExecPetalProgram.program bankReg bankStack d
    bankReg_injective bankStack_injective ht
  change Eval petalCall n (embedState bankReg bankStack d a) (embedState bankReg bankStack d b) at he
  rw [hstart] at he
  let e := embedState bankReg bankStack d b
  have hs (i : Fin 9) : e.stacks (bankStack i) = b.stacks i :=
    embedState_stack _ _ _ _ bankStack_injective i
  have h0 : e.stacks 0 = source := embedState_stack_frame _ _ _ _ _ (by decide)
  have h1 : e.stacks 1 = payload := embedState_stack_frame _ _ _ _ _ (by decide)
  have h2 : e.stacks 2 = output := embedState_stack_frame _ _ _ _ _ (by decide)
  have heq : e = state e.regs source payload output
      (encodeClause (ExecPetalProgram.result C H)) (encodeClause H) := by
    apply congrArg₂ StructuredProgram.State.mk rfl
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact hs 0
    · exact hs 1
    · exact hs 2
    · exact hs 3
    · exact hs 4
    · exact hs 5
    · exact hs 6
    · exact hs 7
    · exact hs 8
  exact ⟨n, hn, e.regs, heq ▸ he⟩

theorem transfer_in (regs : Regs) (source output bits core : List Bool) :
    Eval (transfer 1 3) (3 * bits.length + 3)
      (state regs source bits.reverse output [] core)
      (state (readRegs regs 0 1 none) source [] output bits core) := by
  have h := ListRegisterProgram.transfer_run (r := 13) (s := 12) 1 3 0 1
    (by decide) (by decide) regs (state regs source bits.reverse output [] core).stacks
  have hs : StackRoutines.transferStacks 1 3 (state regs source bits.reverse output [] core).stacks =
      (state (readRegs regs 0 1 none) source [] output bits core).stacks := by
    funext i
    fin_cases i <;> simp [state, StackRoutines.transferStacks]
  have hlen : ((state regs source bits.reverse output [] core).stacks 1).length = bits.length := by
    simp [state]
  rw [hs] at h
  apply Eval.call
  simpa [ListRegisterProgram.Run, StructuredProgram.State.withPC, state, hlen] using h

theorem transfer_out (regs : Regs) (source output bits core : List Bool) :
    Eval (transfer 3 1) (3 * bits.length + 3)
      (state regs source [] output bits core)
      (state (readRegs regs 0 1 none) source bits.reverse output [] core) := by
  have h := ListRegisterProgram.transfer_run (r := 13) (s := 12) 3 1 0 1
    (by decide) (by decide) regs (state regs source [] output bits core).stacks
  have hs : StackRoutines.transferStacks 3 1 (state regs source [] output bits core).stacks =
      (state (readRegs regs 0 1 none) source bits.reverse output [] core).stacks := by
    funext i
    fin_cases i <;> simp [state, StackRoutines.transferStacks]
  have hlen : ((state regs source [] output bits core).stacks 3).length = bits.length := by
    simp [state]
  rw [hs] at h
  apply Eval.call
  simpa [ListRegisterProgram.Run, StructuredProgram.State.withPC, state, hlen] using h

theorem emitReg_injective : Function.Injective emitReg := by decide
theorem emitStack_injective : Function.Injective emitStack := by decide

private theorem embed_emit (regs : Regs) (v p f : Bool)
    (source₀ payload₀ output₀ source payload output work core : List Bool) :
    embedState emitReg emitStack (state regs source₀ payload₀ output₀ [] core)
      (SubexpNormalizeProgram.filterState v p f source work output payload) =
      state (flags regs v p f) source payload output work core := by
  apply embedState_eq_of_ports _ _ _ _ _ emitReg_injective emitStack_injective
  · intro i; fin_cases i <;> simp [emitReg, flags, state, SubexpNormalizeProgram.filterState]
  · intro i hi
    have h10 : i ≠ 10 := fun h => hi ⟨0, h.symm⟩
    have h11 : i ≠ 11 := fun h => hi ⟨1, h.symm⟩
    have h12 : i ≠ 12 := fun h => hi ⟨2, h.symm⟩
    simp [state, flags, h10, h11, h12]
  · intro i; fin_cases i <;> rfl
  · intro i hi
    have h0 : i ≠ 0 := fun h => hi ⟨0, h.symm⟩
    have h3 : i ≠ 3 := fun h => hi ⟨1, h.symm⟩
    have h2 : i ≠ 2 := fun h => hi ⟨2, h.symm⟩
    have h1 : i ≠ 1 := fun h => hi ⟨3, h.symm⟩
    fin_cases i <;> simp_all [state]

theorem emit_eval (regs : Regs) (bits source output core : List Bool) (hsel : regs 12 = true) :
    Eval emit (5 * bits.length + 12)
      (state regs source bits.reverse output [] core)
      (state (flags regs false true false) source []
        (true :: (Encoding.frame bits ++ output)) [] core) := by
  have h := eval_call_lifted SubexpNormalizeProgram.emitIfSelectedProgram emitReg emitStack
    (state regs source bits.reverse output [] core) emitReg_injective emitStack_injective
    (SubexpNormalizeProgram.emitIfSelected_trace true bits source [] output (regs 10) (regs 11))
  rw [embed_emit, embed_emit] at h
  have hflags : flags regs (regs 10) (regs 11) true = regs := by
    simpa only [hsel] using flags_self regs
  simpa [hflags, SubexpNormalizeProgram.emitIfSelectedSteps] using h

theorem callback_eval (C H : Clause) (regs : Regs) (source output : List Bool) :
    ∃ n ≤ cost H (encodeClause C), ∃ rf : Regs,
      rf 10 = false ∧ rf 11 = true ∧ rf 12 = false ∧
      Eval callback n (state regs source (encodeClause C).reverse output [] (encodeClause H))
        (state rf source []
          (true :: (Encoding.frame (encodeClause (ExecPetalProgram.result C H)) ++ output))
          [] (encodeClause H)) := by
  obtain ⟨n, hn, rf, he⟩ := petalCall_eval C H (readRegs regs 0 1 none) source [] output
  let restored := readRegs rf 0 1 none
  let selected := Function.update restored 12 true
  have hset : Eval (RecordPrograms.atom (.set 12 true)) 1
      (state restored source (encodeClause (ExecPetalProgram.result C H)).reverse output [] (encodeClause H))
      (state selected source (encodeClause (ExecPetalProgram.result C H)).reverse output [] (encodeClause H)) :=
    .base (.atom _ _)
  have hfull := (transfer_in regs source output (encodeClause C) (encodeClause H)).seq
    (he.seq ((transfer_out rf source output (encodeClause (ExecPetalProgram.result C H))
      (encodeClause H)).seq (hset.seq (emit_eval selected _ _ _ _ (by simp [selected])))))
  have hlen := ExecPetalProgram.result_encoded_length_le id C H
  change (encodeClause (ExecPetalProgram.result C H)).length ≤ (encodeClause C).length at hlen
  refine ⟨_, ?_, flags selected false true false, ?_, ?_, ?_, hfull⟩
  · dsimp [cost]
    nlinarith
  · simp [flags]
  · simp [flags]
  · simp [flags]

theorem record_state (regs : Regs) (source payload output clause core tail bits : List Bool)
    (v p f : Bool) :
    RecordPrograms.state ports (state regs source payload output clause core) v p f tail bits =
      state (flags regs v p f) tail bits output clause core := by
  apply congrArg₂ StructuredProgram.State.mk rfl
  funext i
  fin_cases i <;> simp [ ports, state]

theorem callback_contract (H : Clause) :
    RecordPrograms.CallbackContractWithOn ports callback (fun _ => false) (cost H)
      (invariant H) (Effect H) ExecClauseFiltersProgram.ClausePayload := by
  intro bits tail base hbits hbase
  obtain ⟨C, rfl⟩ := hbits
  obtain ⟨regs, source, output, payload, rfl⟩ := hbase
  obtain ⟨n, hn, rf, h10, h11, h12, he⟩ :=
    callback_eval C H (flags regs false true false) tail output
  let out := true :: (Encoding.frame (encodeClause (ExecPetalProgram.result C H)) ++ output)
  let next := state rf [] [] out [] (encodeClause H)
  have hflags : flags rf false true false = rf := by
    simpa only [h10, h11, h12] using flags_self rf
  refine ⟨n, next, hn, ⟨rf, [], out, [], rfl⟩, ?_, ?_⟩
  · simp [Effect, next, state, out]
  · simpa only [next, record_state, hflags] using he

theorem visits_result (H : Clause) {records : List (List Bool)} {before after : Data}
    (h : RecordPrograms.Visits (fun _ => false) (Effect H) records before after)
    (acc : List (List Bool)) (hacc : before.stacks 2 = Encoding.encodeList id acc) :
    after.stacks 2 = Encoding.encodeList id ((records.map (mapPayload H)).reverse ++ acc) := by
  induction h generalizing acc with
  | nil base => simpa using hacc
  | hit ht _ => cases ht
  | @miss bits records before middle after _ he _ ih =>
    have hm : middle.stacks 2 = Encoding.encodeList id (mapPayload H bits :: acc) := by
      simpa [Effect, hacc, Encoding.encodeList] using he
    simpa [List.map_cons, List.reverse_cons, List.append_assoc] using ih _ hm

theorem records_map (F : Formula) (H : Clause) :
    (ExecClauseFiltersProgram.formulaRecords F).map (mapPayload H) =
      ExecClauseFiltersProgram.formulaRecords (petals F H) := by
  induction F with
  | nil => rfl
  | cons C F ih =>
    simp [ExecClauseFiltersProgram.formulaRecords, petals] at ih ⊢

theorem budget_le (H : Clause) (records : List (List Bool)) :
    3 + RecordPrograms.budget (cost H) records ≤
      160 * ((encodeClause H).length + 1) * ((Encoding.encodeList id records).length + 1) := by
  induction records with
  | nil => simp [RecordPrograms.budget, Encoding.encodeList]; omega
  | cons x xs ih =>
    simp only [RecordPrograms.budget, cost, Encoding.length_encodeList_cons, id_eq]
    nlinarith

theorem scan_eval (F : Formula) (H : Clause) (acc : List (List Bool)) (regs : Regs) :
    ∃ n ≤ 160 * ((encodeClause H).length + 1) * ((encodeFormula F).length + 1),
      ∃ rf : Regs, Eval scan n
        (state regs (encodeFormula F) [] (Encoding.encodeList id acc) [] (encodeClause H))
        (state rf [] [] (Encoding.encodeList id
          ((ExecClauseFiltersProgram.formulaRecords (petals F H)).reverse ++ acc)) [] (encodeClause H)) := by
  let d := state regs (encodeFormula F) [] (Encoding.encodeList id acc) [] (encodeClause H)
  obtain ⟨n, next, hn, hnext, hhistory, he⟩ := RecordPrograms.iterate_run_with_on
    ports callback (fun _ => false) (cost H) (invariant H) (Effect H)
    ExecClauseFiltersProgram.ClausePayload (callback_contract H)
    (ExecClauseFiltersProgram.formulaRecords F) [] d
    (ExecClauseFiltersProgram.valid_formulaRecords F) ⟨regs, _, _, [], rfl⟩
    (regs 10) (regs 11) (regs 12)
  have hout := visits_result H hhistory acc (show d.stacks 2 = _ from rfl)
  obtain ⟨rf, source, output, payload, rfl⟩ := hnext
  have hout' : output = Encoding.encodeList id
      ((ExecClauseFiltersProgram.formulaRecords (petals F H)).reverse ++ acc) := by
    simpa [state, records_map] using hout
  have hany : (ExecClauseFiltersProgram.formulaRecords F).any (fun _ => false) = false := by simp
  refine ⟨n, hn.trans ?_, flags rf false true false, ?_⟩
  · simpa only [← ExecClauseFiltersProgram.encodeFormula_records] using
      budget_le H (ExecClauseFiltersProgram.formulaRecords F)
  · simpa only [d, List.append_nil, record_state, flags_self,
      ← ExecClauseFiltersProgram.encodeFormula_records, hany,
      SubexpNormalizeProgram.unread_false, hout'] using he

theorem pushOutput_eval (regs : Regs) (source output core : List Bool) :
    Eval pushOutput 2 (state regs source [] output [] core)
      (state (Function.update regs 0 false) source [] (false :: output) [] core) := by
  have h := Eval.seq
    (Eval.base (StructuredProgram.Eval.atom (StructuredProgram.Atom.set (r := 13) (s := 12) 0 false)
      (state regs source [] output [] core)))
    (Eval.base (StructuredProgram.Eval.atom (StructuredProgram.Atom.push (r := 13) (s := 12) 2 0)
      ((StructuredProgram.Atom.set 0 false).eval (state regs source [] output [] core))))
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  apply congrArg₂ StructuredProgram.State.mk
  · rfl
  · funext i
    fin_cases i <;> simp [state, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
 StructuredProgram.State.ofCfg, execInstr]

theorem command_eval (F : Formula) (H : Clause) (regs : Regs) :
    ∃ n ≤ 160 * ((encodeClause H).length + 1) * ((encodeFormula F).length + 1) + 2,
      ∃ rf : Regs, Eval command n
        (state regs (encodeFormula F) [] [] [] (encodeClause H))
        (state rf [] [] (Encoding.encodeList id
          (ExecClauseFiltersProgram.formulaRecords (petals F H)).reverse) [] (encodeClause H)) := by
  obtain ⟨n, hn, rf, he⟩ := scan_eval F H [] (Function.update regs 0 false)
  simp only [List.append_nil] at he
  exact ⟨2 + n, by omega, rf, (pushOutput_eval regs _ [] _).seq he⟩

theorem program_runsIn (F : Formula) (H : Clause) (regs : Regs) :
    ∃ rf : Regs, RunsIn program
      (170 * ((encodeClause H).length + 1) * ((encodeFormula F).length + 1))
      ((state regs (encodeFormula F) [] [] [] (encodeClause H)).withPC (some program.entry))
      ((state rf [] [] (Encoding.encodeList id
        (ExecClauseFiltersProgram.formulaRecords (petals F H)).reverse) [] (encodeClause H)).withPC none) := by
  obtain ⟨n, hn, rf, he⟩ := command_eval F H regs
  exact ⟨rf, n + 1, by nlinarith, compiled_halt_trace he 0 2⟩

end SubexponentialSAT.ExecPetalFamilyProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecPetalChildProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.size_forCmd _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.NegatedCoreProgram.unitCode_encodeNat _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.embedState_project _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.projectState_embed _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-! Actual construction of the petal child. The core, selected family, and
parent occupy the same three ports as the core-child program. -/
namespace SubexponentialSAT.ExecPetalChildProgram
open BitProgram StructuredCalls
open ExecClauseRelationScan (Clause Formula encodeClause encodeFormula)
open ExecClauseFiltersProgram

theorem familyReg_injective : Function.Injective familyReg := Fin.castAdd_injective 13 2
theorem familyStack_injective : Function.Injective familyStack := by decide

theorem familyCall_eval (selected : Formula) (H : Clause) (regs : Regs)
    (master parent : List Bool) :
    ∃ n ≤ 170 * ((encodeClause H).length + 1) * ((encodeFormula selected).length + 1),
      ∃ rf : Regs, Eval familyCall n
        (frame regs (encodeFormula selected) (encodeClause H) master parent [])
        (frame rf [] (encodeClause H) master parent
          (Encoding.encodeList id (formulaRecords (ExecPetalFamilyProgram.petals selected H)).reverse)) := by
  let d := frame regs (encodeFormula selected) (encodeClause H) master parent []
  obtain ⟨rf, n, hn, ht⟩ := ExecPetalFamilyProgram.program_runsIn selected H (regs ∘ familyReg)
  let a := ExecPetalFamilyProgram.state (regs ∘ familyReg) (encodeFormula selected) [] [] [] (encodeClause H)
  let b := ExecPetalFamilyProgram.state rf [] []
    (Encoding.encodeList id (formulaRecords (ExecPetalFamilyProgram.petals selected H)).reverse) [] (encodeClause H)
  have hstart : embedState familyReg familyStack d a = d := by
    apply embedState_eq_of_ports _ _ _ _ _ familyReg_injective familyStack_injective
    · intro i; rfl
    · intro i hi; rfl
    · intro i; fin_cases i <;> rfl
    · intro i hi; rfl
  have he := eval_call_lifted ExecPetalFamilyProgram.program familyReg familyStack d
    familyReg_injective familyStack_injective ht
  change Eval familyCall n (embedState familyReg familyStack d a)
    (embedState familyReg familyStack d b) at he
  rw [hstart] at he
  let e := embedState familyReg familyStack d b
  have hs (i : Fin 12) : e.stacks (familyStack i) = b.stacks i :=
    embedState_stack _ _ _ _ familyStack_injective i
  have h10 : e.stacks 10 = [] := embedState_stack_frame _ _ _ _ _ (by decide)
  have h11 : e.stacks 11 = [] := embedState_stack_frame _ _ _ _ _ (by decide)
  have h12 : e.stacks 12 = master := embedState_stack_frame _ _ _ _ _ (by decide)
  have h13 : e.stacks 13 = parent := embedState_stack_frame _ _ _ _ _ (by decide)
  have heq : e = frame e.regs [] (encodeClause H) master parent
      (Encoding.encodeList id (formulaRecords (ExecPetalFamilyProgram.petals selected H)).reverse) := by
    apply congrArg₂ StructuredProgram.State.mk rfl
    funext i
    fin_cases i
    · exact hs 0
    · exact hs 3
    · exact hs 4
    · exact hs 5
    · exact hs 6
    · exact hs 7
    · exact hs 8
    · exact hs 9
    · exact hs 10
    · exact hs 11
    · exact h10
    · exact h11
    · exact h12
    · exact h13
    · exact hs 2
    · exact hs 1
  exact ⟨n, hn, e.regs, heq ▸ he⟩

theorem copySelected_eval (regs : Regs) (core selected parent : List Bool) :
    Eval copySelected (7 * selected.length + 5)
      (frame regs [] core selected parent [])
      (frame (readRegs regs 0 1 none) selected core selected parent []) := by
  have h := ListRegisterProgram.copy_run (r := 15) (s := 16) 12 0 10 0 1
    (by decide) (by decide) (by decide) (by decide) regs
    (frame regs [] core selected parent []).stacks rfl
  have hs : StackRoutines.copyStacks 12 0 (frame regs [] core selected parent []).stacks =
      (frame (readRegs regs 0 1 none) selected core selected parent []).stacks := by
    funext i
    fin_cases i <;> simp [frame, StackRoutines.copyStacks]
  rw [show (frame regs [] core selected parent []).stacks 12 = selected by rfl] at h
  rw [hs] at h
  exact Eval.call _ (by
    simpa only [ListRegisterProgram.Run, StructuredProgram.State.withPC, frame] using h)

theorem clearCore_eval (regs : Regs) (core selected parent output : List Bool) :
    Eval (clear 9) (2 * core.length + 3)
      (state regs core [] selected parent output [])
      (state (reset regs) [] [] selected parent output []) := by
  have h := clear_eval 9 (state regs core [] selected parent output [])
  have heq : cleared 9 (state regs core [] selected parent output []) =
      state (reset regs) [] [] selected parent output [] := by
    apply congrArg₂ StructuredProgram.State.mk rfl
    funext i
    fin_cases i <;> simp [state, StackRoutines.clearStacks]
  change Eval (clear 9) (2 * core.length + 3)
    (state regs core [] selected parent output []) _ at h
  rw [heq] at h
  exact h

theorem petals_length_le (selected : Formula) (H : Clause) :
    (encodeFormula (petals selected H)).length ≤ (encodeFormula selected).length := by
  induction selected with
  | nil => exact le_rfl
  | cons C F ih =>
    have hc := ExecPetalProgram.result_encoded_length_le id C H
    change (encodeClause (ExecPetalProgram.result C H)).length ≤ (encodeClause C).length at hc
    simp only [petals, List.map_cons, encodeFormula, Encoding.length_encodeList_cons] at ih ⊢
    omega

theorem prepare_eval (F selected : Formula) (H : Clause) (regs : Regs) :
    ∃ n ≤ 6000 * (volume F selected H)^2, ∃ rf : Regs,
      Eval prepare n (state regs (encodeClause H) [] (encodeFormula selected) (encodeFormula F) [] [])
        (state rf [] [] []
          (encodeFormula (petals selected H ++ filtered .equivalent selected F)) [] []) := by
  obtain ⟨n, hn, rf, hf⟩ := familyCall_eval selected H (readRegs regs 0 1 none)
    (encodeFormula selected) (encodeFormula F)
  let acc := (formulaRecords (petals selected H)).reverse
  obtain ⟨m, hm, final, he⟩ := ExecCoreChildProgram.eraseWithAccumulator_eval
    selected F acc (reset rf)
  have hresult : acc.reverse ++ formulaRecords (filtered .equivalent selected F) =
      formulaRecords (petals selected H ++ filtered .equivalent selected F) := by
    simp [acc, formulaRecords]
  rw [hresult, ← encodeFormula_records] at he
  have hacc : (Encoding.encodeList id acc).length = (encodeFormula (petals selected H)).length := by
    simp only [acc, encoded_reverse_length, ← encodeFormula_records]
  have hp := petals_length_le selected H
  have hvolume : (encodeFormula selected).length + (encodeFormula F).length +
      (Encoding.encodeList id acc).length + 1 ≤ 2 * volume F selected H := by
    rw [hacc]
    dsimp [volume]
    omega
  have hm' : m ≤ 3996 * (volume F selected H)^2 := by
    apply hm.trans
    calc
      _ ≤ 999 * (2 * volume F selected H)^2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hvolume 2)
      _ = _ := by ring
  refine ⟨(7 * (encodeFormula selected).length + 5) +
    (n + ((2 * (encodeClause H).length + 3) + m)), ?_, final, ?_⟩
  · dsimp [volume] at *
    nlinarith
  · exact (copySelected_eval regs (encodeClause H) (encodeFormula selected) (encodeFormula F)).seq
      (hf.seq ((clearCore_eval rf (encodeClause H) (encodeFormula selected)
        (encodeFormula F) (Encoding.encodeList id acc)).seq he))

theorem formulaCode_encoding (F : List (List ℕ)) :
    formulaCode F = Encoding.encodeList (Encoding.encodeList Encoding.encodeNat) F := by
  rw [← ExecClauseRelationScan.encodeFormula_codes]
  exact (SubexpNormalizationProgram.formulaCode_fields F).symm

theorem petals_codes (selected : List (List ℕ)) (H : List ℕ) :
    petals (ExecClauseRelationScan.codeFormula selected) (ExecClauseRelationScan.codeClause H) =
      ExecClauseRelationScan.codeFormula (petals selected H) := by
  simpa [petals, ExecPetalProgram.result, ExecClauseRelationScan.codeFormula,
    ExecClauseRelationScan.codeClause] using
    ExecCNFCodeTransport.petal_family_map Encoding.encodeNat Encoding.encodeNat_injective selected H

theorem prepare_codes_eval (F selected : List (List ℕ)) (H : List ℕ) (regs : Regs) :
    ∃ n ≤ 6000 * (inputVolume F selected H)^2, ∃ rf : Regs,
      Eval prepare n (state regs (clauseCode H) [] (formulaCode selected) (formulaCode F) [] [])
        (state rf [] [] [] (formulaCode (petals selected H ++ ExecCNF.eraseClauses F selected)) [] []) := by
  obtain ⟨n, hn, rf, he⟩ := prepare_eval (ExecClauseRelationScan.codeFormula F)
    (ExecClauseRelationScan.codeFormula selected) (ExecClauseRelationScan.codeClause H) regs
  rw [petals_codes, ExecCoreChildProgram.filtered_codes] at he
  have happend : ExecClauseRelationScan.codeFormula (petals selected H) ++
      ExecClauseRelationScan.codeFormula (ExecCNF.eraseClauses F selected) =
      ExecClauseRelationScan.codeFormula (petals selected H ++ ExecCNF.eraseClauses F selected) := by
    simp [ExecClauseRelationScan.codeFormula]
  rw [happend] at he
  refine ⟨n, ?_, rf, ?_⟩
  · simpa [volume, inputVolume, formulaCode_encoding, clauseCode,
      ExecCleanLiteralsProgram.clauseCode,
      ExecClauseRelationScan.encodeFormula_codes,
      ExecClauseRelationScan.encodeClause_codes] using hn
  · simpa only [formulaCode_encoding, ExecCleanLiteralsProgram.clauseCode,
      ExecClauseRelationScan.encodeFormula_codes,
      ExecClauseRelationScan.encodeClause_codes] using he

theorem encode_append_length_le {α : Type*} (enc : α → List Bool) (xs ys : List α) :
    (Encoding.encodeList enc (xs ++ ys)).length ≤
      (Encoding.encodeList enc xs).length + (Encoding.encodeList enc ys).length := by
  induction xs with
  | nil => simp [Encoding.encodeList]
  | cons x xs ih =>
    simp only [List.cons_append, Encoding.length_encodeList_cons]
    omega

theorem petals_code_length_le (selected : List (List ℕ)) (H : List ℕ) :
    (formulaCode (petals selected H)).length ≤ (formulaCode selected).length := by
  have h := petals_length_le (ExecClauseRelationScan.codeFormula selected)
    (ExecClauseRelationScan.codeClause H)
  simpa only [formulaCode_encoding, petals_codes,
    ExecClauseRelationScan.encodeFormula_codes] using h

theorem prepared_length_le (F selected : List (List ℕ)) (H : List ℕ) :
    (formulaCode (petals selected H ++ ExecCNF.eraseClauses F selected)).length + 1 ≤
      inputVolume F selected H := by
  have hp := petals_code_length_le selected H
  have he := Encoding.length_encodeList_filter_le clauseCode
    (fun C => !(selected.any fun D => ExecCNF.equivalent C D)) F
  change (formulaCode (ExecCNF.eraseClauses F selected)).length ≤ (formulaCode F).length at he
  have ha := encode_append_length_le clauseCode (petals selected H) (ExecCNF.eraseClauses F selected)
  change (formulaCode (petals selected H ++ ExecCNF.eraseClauses F selected)).length ≤
    (formulaCode (petals selected H)).length + (formulaCode (ExecCNF.eraseClauses F selected)).length at ha
  unfold inputVolume
  omega

theorem result_length_le (F selected : List (List ℕ)) (H : List ℕ) :
    (formulaCode (result F selected H)).length + 1 ≤ inputVolume F selected H := by
  have ha := ExecCNF.length_encodeList_absorb_le clauseCode
    (petals selected H ++ ExecCNF.eraseClauses F selected)
  change (formulaCode (result F selected H)).length ≤
    (formulaCode (petals selected H ++ ExecCNF.eraseClauses F selected)).length at ha
  exact (Nat.add_le_add_right ha 1).trans (prepared_length_le F selected H)

theorem command_eval (F selected : List (List ℕ)) (H : List ℕ) (d : Data)
    (hcore : d.stacks 9 = clauseCode H) (hselected : d.stacks 12 = formulaCode selected)
    (hsource : d.stacks 13 = formulaCode F) (hready : InputReady d) :
    ∃ n ≤ 19000 * (inputVolume F selected H)^2, ∃ e : Data,
      Eval command n d e ∧ SubexpNormalizationProgram.Ready e ∧
      e.stacks 13 = formulaCode (result F selected H) := by
  have hd : d = state d.regs (clauseCode H) [] (formulaCode selected) (formulaCode F) [] [] := by
    simpa only [hcore, hselected, hsource] using ExecCoreChildProgram.inputReady_eq_state d hready
  obtain ⟨n, hn, rf, hp⟩ := prepare_codes_eval F selected H d.regs
  let a := state rf [] [] [] (formulaCode (petals selected H ++ ExecCNF.eraseClauses F selected)) [] []
  obtain ⟨m, hm, e, he, hr, ho⟩ := SubexpNormalizationProgram.absorb_eval
    (petals selected H ++ ExecCNF.eraseClauses F selected) a rfl (ExecClauseFiltersProgram.state_ready _ _)
  have hm' : m ≤ 2200 * (inputVolume F selected H)^2 :=
    hm.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (prepared_length_le F selected H) 2))
  refine ⟨n + m, by omega, e, ?_, hr, ho⟩
  rw [hd]
  exact hp.seq he

end SubexponentialSAT.ExecPetalChildProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_RegisterResetProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.size_forCmd _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_stack_self _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_one _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_three _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_two _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_zero _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_equivalent _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_reverse _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_stacks _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_strict _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_found _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_payload _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_present _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_source _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_state _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_tag _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.embedState_project _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.projectState_embed _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-! Fixed finite register initialization. The list of ports is part of the
program, not input data; every reset is one actual Boolean-register instruction. -/

namespace SubexponentialSAT.RegisterResetProgram

open BitProgram StructuredCalls

theorem clear_eval {r s : ℕ} (ports : List (Fin r)) (a : State r s) :
    Eval (clear ports) ports.length a (cleared ports a) := by
  induction ports generalizing a with
  | nil =>
      have he : cleared [] a = a := by cases a; rfl
      rw [he]
      exact .base (.skip _)
  | cons i rest ih =>
      let b : State r s := ⟨Function.update a.regs i false, a.stacks⟩
      have hfirst : Eval (.base (.atom (.set i false))) 1 a b :=
        .base (.atom _ _)
      have hlast : cleared rest b = cleared (i :: rest) a := by
        apply congrArg₂ StructuredProgram.State.mk
        · funext j
          by_cases hj : j = i <;> by_cases hr : j ∈ rest <;>
            simp [ b, hj, hr ]
        · rfl
      have h := hfirst.seq (ih b)
      rw [hlast] at h
      simpa only [clear, List.length_cons, Nat.add_comm] using h

theorem all_eval {r s : ℕ} (a : State r s) : Eval all r a (zeroed a) := by
  have h := clear_eval (List.finRange r) a
  have he : cleared (List.finRange r) a = zeroed a := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i
      simp [ ]
    · rfl
  simpa only [all, List.length_finRange, he] using h

end SubexponentialSAT.RegisterResetProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SqrtLogSpace_DisjointReuse_NegatedCoreProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.size_forCmd _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_equivalent _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_reverse _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_stacks _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_strict _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.Filter.unread_false _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.embedState_project _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.projectState_embed _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Concrete negated singleton generation for the disjoint B child.
The fixed routine consumes a unary literal-record list on stack 0 and prepends
its negated singleton clauses to the encoded formula on stack 2. -/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.NegatedCoreProgram

open BitProgram StructuredCalls

theorem copyQuery_eval (d : Data) (htmp : d.stacks 6 = []) :
    Eval copyQuery (7 * (d.stacks 1).length + 5) d (copied d) := by
  apply Eval.call
  simpa [copyQueryProgram, copied, StructuredProgram.State.withPC] using
    ListRegisterProgram.copy_run (r := 10) (s := 8) 1 7 6 0 1
      (by decide) (by decide) (by decide) (by decide) d.regs d.stacks htmp

theorem seed_eval (d : Data) : Eval seed 2 d (seeded d) := by
  have h := (Eval.base (StructuredProgram.Eval.atom
    (StructuredProgram.Atom.set (r := 10) (s := 8) 0 false) d)).seq
    (Eval.base (StructuredProgram.Eval.atom (StructuredProgram.Atom.push 3 0)
      ((StructuredProgram.Atom.set 0 false).eval d)))
  simpa [seed, RecordPrograms.atom, seeded, StructuredProgram.Atom.eval,
    StructuredProgram.Atom.instr, StructuredProgram.State.ofCfg,
    StructuredProgram.State.withPC, execInstr] using h

theorem innerStack_injective : Function.Injective innerStack := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [innerStack]

theorem innerEmit_eval (bits : List Bool) (d : Data)
    (hq : d.stacks 1 = bits.reverse) :
    Eval innerEmit (5 * bits.length + 7) d (innerResult bits d) := by
  let a := SubexpNormalizeProgram.filterState (d.regs 7) (d.regs 8) (d.regs 9)
    (d.stacks 0) (d.stacks 6) (d.stacks 3) bits.reverse
  let b := SubexpNormalizeProgram.filterState true false (d.regs 9)
    (d.stacks 0) (d.stacks 6) (true :: (Encoding.frame bits ++ d.stacks 3)) []
  have ha : embedState ExecLiteralDedupProgram.emitReg innerStack d a = d := by
    apply embedState_eq_of_ports _ _ _ _ _
      ExecLiteralDedupProgram.emitReg_injective innerStack_injective
    · intro i
      fin_cases i <;> simp [a, ExecLiteralDedupProgram.emitReg,
        SubexpNormalizeProgram.filterState]
    · intro i _
      rfl
    · intro i
      fin_cases i <;> simp [a, innerStack, SubexpNormalizeProgram.filterState, hq]
    · intro i _
      rfl
  have hb : embedState ExecLiteralDedupProgram.emitReg innerStack d b = innerResult bits d := by
    apply embedState_eq_of_ports _ _ _ _ _
      ExecLiteralDedupProgram.emitReg_injective innerStack_injective
    · intro i
      fin_cases i <;> simp [b, innerResult, ExecLiteralDedupProgram.emitReg,
        SubexpNormalizeProgram.filterState]
    · intro i hi
      have h7 : i ≠ 7 := fun h => hi ⟨0, h.symm⟩
      have h8 : i ≠ 8 := fun h => hi ⟨1, h.symm⟩
      simp [innerResult, h7, h8]
    · intro i
      fin_cases i <;> simp [b, innerResult, innerStack,
        SubexpNormalizeProgram.filterState]
    · intro i hi
      have h1 : i ≠ 1 := fun h => hi ⟨3, h.symm⟩
      have h3 : i ≠ 3 := fun h => hi ⟨2, h.symm⟩
      simp [innerResult, h1, h3]
  have he := eval_call_lifted SubexpNormalizeProgram.emitRecordProgram
    ExecLiteralDedupProgram.emitReg innerStack d
    ExecLiteralDedupProgram.emitReg_injective innerStack_injective
    (SubexpNormalizeProgram.emitRecord_trace bits (d.stacks 0) (d.stacks 6)
      (d.stacks 3) (d.regs 7) (d.regs 8) (d.regs 9))
  change Eval innerEmit (5 * bits.length + 7)
    (embedState _ _ d a) (embedState _ _ d b) at he
  simpa only [ha, hb] using he

theorem transferClause_eval (d : Data) :
    Eval transferClause (3 * (d.stacks 3).length + 3) d (transferred d) := by
  apply Eval.call
  simpa [transferClauseProgram, transferred, StructuredProgram.State.withPC] using
    ListRegisterProgram.transfer_run (r := 10) (s := 8) 3 1 0 1
      (by decide) (by decide) d.regs d.stacks

theorem select_eval (d : Data) : Eval select 1 d (selected d) := by
  simpa [select, RecordPrograms.atom, selected, StructuredProgram.Atom.eval,
    StructuredProgram.Atom.instr, StructuredProgram.State.ofCfg,
    StructuredProgram.State.withPC, execInstr] using
    Eval.base (StructuredProgram.Eval.atom (StructuredProgram.Atom.set 9 true) d)

theorem callback_eval (c : ℕ) (d : Data)
    (hquery : d.stacks 1 = (Encoding.encodeNat c).reverse)
    (hclean : ExecLiteralDedupProgram.Clean d) :
    ∃ t ≤ 200 * ((Encoding.encodeNat c).length + 1), ∃ e : Data,
      Eval callback t d e ∧ ExecLiteralDedupProgram.Clean e ∧
      e.stacks 0 = d.stacks 0 ∧ e.stacks 1 = [] ∧
      e.stacks 2 = true :: (Encoding.frame (clauseCode [SubexpFrontend.negateCode c]) ++
        d.stacks 2) ∧ e.regs 7 = false ∧ e.regs 8 = true ∧ e.regs 9 = false := by
  rcases hclean with ⟨h3, h4, h5, h6, h7⟩
  let a := ExecCNFSubset.cleared 1 (copied d)
  have ha7 : a.stacks 7 = (Encoding.encodeNat c).reverse := by
    simp [a, StackRoutines.clearStacks, copied,
      StackRoutines.copyStacks, hquery, h7]
  obtain ⟨b, hb, hb1, hb0, hb2, hb3, hb4, hb5, hb6, hb7, _, _, _⟩ :=
    SubexpTautologyProgram.negateQuery_eval c a ha7
      (by simp [a, StackRoutines.clearStacks])
      (by simp [a, StackRoutines.clearStacks, copied,
        StackRoutines.copyStacks, h5])
      (by simp [a, StackRoutines.clearStacks, copied,
        StackRoutines.copyStacks, h6])
  let q := seeded (ExecCNFSubset.cleared 7 b)
  let bits := Encoding.encodeNat (SubexpFrontend.negateCode c)
  let w := innerResult bits q
  let z := selected (transferred w)
  have hq1 : q.stacks 1 = bits.reverse := by
    simpa [q, bits, seeded, ExecCNFSubset.cleared, StackRoutines.clearStacks] using hb1
  have hq3 : q.stacks 3 = [false] := by
    simp [q, seeded, StackRoutines.clearStacks, hb3,
      a, copied, StackRoutines.copyStacks, h3]
  have hw3 : w.stacks 3 = clauseCode [SubexpFrontend.negateCode c] := by
    simp [w, innerResult, hq3, clauseCode, SubexpTautologyProgram.encodedClause,
      Encoding.encodeList, bits]
  have hz1 : z.stacks 1 = (clauseCode [SubexpFrontend.negateCode c]).reverse := by
    have hw1 : w.stacks 1 = [] := by simp [w, innerResult]
    simpa [z, selected, transferred, StackRoutines.transferStacks, hw1] using
      congrArg List.reverse hw3
  obtain ⟨e, he, he0, he1, he2, he3, he4, he5, he6, he7, hr7, hr8, hr9⟩ :=
    ExecLiteralDedupProgram.emitCall_eval true (clauseCode [SubexpFrontend.negateCode c]) z
      hz1 (by simp [z, selected])
  let t := (7 * (d.stacks 1).length + 5) +
    ((2 * ((copied d).stacks 1).length + 3) +
    (SubexpNegatedQueryProgram.steps c + ((2 * (b.stacks 7).length + 3) +
    (2 + ((5 * bits.length + 7) + ((3 * (w.stacks 3).length + 3) +
    (1 + (SubexpNormalizeProgram.emitIfSelectedSteps true
      (clauseCode [SubexpFrontend.negateCode c]) + 1))))))))
  refine ⟨t, ?_, e, ?_, ?_, ?_, he1, ?_, hr7, hr8, hr9⟩
  · have hn := SubexpNegatedQueryProgram.steps_le c
    have hbits : bits.length ≤ (Encoding.encodeNat c).length + 1 := by
      dsimp [bits]
      simpa only [Encoding.length_encodeNat] using
        Nat.add_le_add_right (SubexpNegatedQueryProgram.negateCode_le c) 1
    have hc : (clauseCode [SubexpFrontend.negateCode c]).length = 2 * bits.length + 3 := by
      simp [clauseCode, SubexpTautologyProgram.encodedClause, bits]
    have hcopyLen : ((copied d).stacks 1).length = (Encoding.encodeNat c).length := by
      simp [copied, StackRoutines.copyStacks, hquery]
    simp only [t, hquery, hcopyLen, hb7, ha7, hw3, List.length_reverse,
      SubexpNormalizeProgram.emitIfSelectedSteps, ite_true, if_true]
    rw [hc]
    omega
  · exact (copyQuery_eval d h6).seq ((ExecCNFSubset.clear_eval 1 (copied d)).seq
      (hb.seq ((ExecCNFSubset.clear_eval 7 b).seq ((seed_eval _).seq
        ((innerEmit_eval bits q hq1).seq ((transferClause_eval w).seq
          ((select_eval (transferred w)).seq he)))))))
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [z, selected, transferred, StackRoutines.transferStacks] using he3
    · simpa [z, selected, transferred, StackRoutines.transferStacks, w, innerResult,
        q, seeded, ExecCNFSubset.cleared, StackRoutines.clearStacks, hb4,
        a, copied, StackRoutines.copyStacks, h4] using he4
    · simpa [z, selected, transferred, StackRoutines.transferStacks, w, innerResult,
        q, seeded, ExecCNFSubset.cleared, StackRoutines.clearStacks, hb5] using he5
    · simpa [z, selected, transferred, StackRoutines.transferStacks, w, innerResult,
        q, seeded, ExecCNFSubset.cleared, StackRoutines.clearStacks, hb6] using he6
    · simpa [z, selected, transferred, StackRoutines.transferStacks, w, innerResult,
        q, seeded, ExecCNFSubset.cleared, StackRoutines.clearStacks] using he7
  · simpa [z, selected, transferred, StackRoutines.transferStacks, w, innerResult,
      q, seeded, ExecCNFSubset.cleared, StackRoutines.clearStacks, hb0,
      a, copied, StackRoutines.copyStacks] using he0
  · simpa [z, selected, transferred, StackRoutines.transferStacks, w, innerResult,
      q, seeded, ExecCNFSubset.cleared, StackRoutines.clearStacks, hb2,
      a, copied, StackRoutines.copyStacks] using he2

theorem callback_contract :
    RecordPrograms.CallbackContractWithOn ports callback (fun _ => false)
      (fun bits => 200 * (bits.length + 1)) ExecLiteralDedupProgram.Clean
      (fun bits a b => b.stacks 2 = true :: (Encoding.frame (unitCode bits) ++ a.stacks 2))
      (fun bits => ∃ c, bits = Encoding.encodeNat c) := by
  intro bits tail base hbits hbase
  obtain ⟨c, rfl⟩ := hbits
  let d := RecordPrograms.state ports base false true false tail (Encoding.encodeNat c).reverse
  have hd1 : d.stacks 1 = (Encoding.encodeNat c).reverse := by
    simp [d, RecordPrograms.state]
  have hd : ExecLiteralDedupProgram.Clean d := by
    simpa [d] using hbase
  obtain ⟨t, ht, e, he, hclean, h0, h1, h2, h7, h8, h9⟩ := callback_eval c d hd1 hd
  have h0' : e.stacks 0 = tail := by
    simpa [d, ports, RecordPrograms.state, ExecLiteralDedupProgram.ports] using h0
  have hend : RecordPrograms.state ports e false true false tail [] = e :=
    RecordPrograms.state_eq_self ports e _ _ _ _ _ h7 h8 h9 h0' h1
  refine ⟨t, e, ht, hclean, ?_, ?_⟩
  · simpa [d] using h2
  · rw [hend]
    exact he

theorem fold_units (H : List ℕ) (F : List (List ℕ)) :
    (H.map Encoding.encodeNat).foldl
      (fun acc bits => true :: (Encoding.frame (unitCode bits) ++ acc)) (formulaCode F) =
      formulaCode (units H ++ F) := by
  induction H generalizing F with
  | nil => rfl
  | cons c H ih =>
      simp only [List.map_cons, List.foldl_cons, unitCode_encodeNat]
      change (H.map Encoding.encodeNat).foldl _
        (formulaCode ([SubexpFrontend.negateCode c] :: F)) = _
      rw [ih]
      simp [units, List.reverse_cons, List.map_append, List.append_assoc]

theorem command_eval (H : List ℕ) (F : List (List ℕ)) (d : Data)
    (hsource : d.stacks 0 = clauseCode H) (houtput : d.stacks 2 = formulaCode F)
    (hpayload : d.stacks 1 = []) (hclean : ExecLiteralDedupProgram.Clean d) :
    ∃ t, t + 1 ≤ 417 * ((clauseCode H).length + 1) ∧ ∃ e : Data,
      Eval command t d e ∧ e.stacks 2 = formulaCode (units H ++ F) ∧
      (∀ i : Fin 8, i ≠ 2 → e.stacks i = []) := by
  let records := H.map Encoding.encodeNat
  have hrecords : ∀ bits ∈ records, ∃ c, bits = Encoding.encodeNat c := by
    intro bits hbits
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hbits
    exact ⟨c, rfl⟩
  have hencode : Encoding.encodeList id records = clauseCode H :=
    (SubexpTautologyProgram.encodedClause_records H).symm
  have hstart : RecordPrograms.state ports d (d.regs 7) (d.regs 8) (d.regs 9)
      (Encoding.encodeList id records ++ []) [] = d :=
    RecordPrograms.state_eq_self ports d _ _ _ _ _ rfl rfl rfl
      (by simpa only [List.append_nil, hencode] using hsource) hpayload
  obtain ⟨t, next, ht, hn, hvisits, hrun⟩ := RecordPrograms.iterate_run_with_on
    ports callback (fun _ => false) (fun bits => 200 * (bits.length + 1))
    ExecLiteralDedupProgram.Clean
    (fun bits a b => b.stacks 2 = true :: (Encoding.frame (unitCode bits) ++ a.stacks 2))
    (fun bits => ∃ c, bits = Encoding.encodeNat c) callback_contract
    records [] d hrecords hclean (d.regs 7) (d.regs 8) (d.regs 9)
  have hunread : RecordPrograms.unread (fun _ => false) records [] = [] := by
    induction records with
    | nil => rfl
    | cons b rest ih => simp [RecordPrograms.unread, ih]
  have hany : records.any (fun _ => false) = false := by simp
  have hfold := hvisits.fold_of_false (fun _ _ => rfl) (fun a => a.stacks 2)
    (fun acc bits => true :: (Encoding.frame (unitCode bits) ++ acc))
    (fun _ _ _ h => h)
  have hout : next.stacks 2 = formulaCode (units H ++ F) := by
    rw [houtput] at hfold
    exact hfold.trans (fold_units H F)
  let e := RecordPrograms.state ports next false true false [] []
  have hb := RecordPrograms.program_budget_le_input
    (fun bits => 200 * (bits.length + 1)) records 200 200 (by
      intro bits _
      omega)
  change 4 + RecordPrograms.budget (fun bits => 200 * (bits.length + 1)) records ≤
    417 * ((Encoding.encodeList id records).length + 1) at hb
  rw [hencode] at hb
  refine ⟨t, by omega, e, ?_, ?_, ?_⟩
  · simpa only [hstart, hunread, hany, command] using hrun
  · simpa [e] using hout
  · rcases hn with ⟨h3, h4, h5, h6, h7⟩
    intro i hi
    fin_cases i <;> simp_all [e, ports, RecordPrograms.state, ExecLiteralDedupProgram.ports]

theorem program_runsIn (H : List ℕ) (F : List (List ℕ)) (d : Data)
    (hsource : d.stacks 0 = clauseCode H) (houtput : d.stacks 2 = formulaCode F)
    (hpayload : d.stacks 1 = []) (hclean : ExecLiteralDedupProgram.Clean d) :
    ∃ e : Data, e.stacks 2 = formulaCode (units H ++ F) ∧
      (∀ i : Fin 8, i ≠ 2 → e.stacks i = []) ∧
      RunsIn program (417 * ((clauseCode H).length + 1))
        (d.withPC (some program.entry)) (e.withPC none) := by
  obtain ⟨t, ht, e, he, hout, hscratch⟩ := command_eval H F d hsource houtput hpayload hclean
  exact ⟨e, hout, hscratch, t + 1, ht, compiled_halt_trace he 0 2⟩

theorem output_length_le (H : List ℕ) (F : List (List ℕ)) :
    (formulaCode (units H ++ F)).length ≤
      (formulaCode F).length + 8 * (clauseCode H).length := by
  induction H generalizing F with
  | nil => simp [units]
  | cons c H ih =>
      have hneg : (Encoding.encodeNat (SubexpFrontend.negateCode c)).length ≤
          (Encoding.encodeNat c).length + 1 := by
        simpa only [Encoding.length_encodeNat] using
          Nat.add_le_add_right (SubexpNegatedQueryProgram.negateCode_le c) 1
      have hrec := ih ([SubexpFrontend.negateCode c] :: F)
      have heq : units (c :: H) ++ F = units H ++ ([SubexpFrontend.negateCode c] :: F) := by
        simp [units, List.reverse_cons, List.map_append, List.append_assoc]
      rw [heq]
      simp only [formulaCode, Encoding.length_encodeList_cons] at hrec ⊢
      simp only [clauseCode, SubexpTautologyProgram.encodedClause,
        Encoding.length_encodeList_cons, Encoding.length_encodeList_nil] at hrec ⊢
      omega

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.NegatedCoreProgram
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SqrtLogSpace_DisjointSparsifyProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.size_forCmd _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseDFSRefinement.pendingBytes_cons _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! List-level outputs for the concrete disjoint splitter.
The declared variable universe is retained by the surrounding controller.
-/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.DisjointBranchProgram

open OAI.Algorithms.SubexponentialSAT.SAT

open BitProgram StructuredCalls

theorem unitRegister_injective : Function.Injective unitRegister :=
  Fin.castAdd_injective 10 5

theorem unitStack_injective : Function.Injective unitStack := by decide

theorem copyCore_eval (d : State 15 16) (h0 : d.stacks 0 = [])
    (h10 : d.stacks 10 = []) :
    Eval copyCore (7 * (d.stacks 9).length + 5) d
      ⟨readRegs d.regs 0 1 none, Function.update d.stacks 0 (d.stacks 9)⟩ := by
  have h := ListRegisterProgram.copy_run (r := 15) (s := 16) 9 0 10 0 1
    (by decide) (by decide) (by decide) (by decide) d.regs d.stacks h10
  apply Eval.call
  simpa only [ListRegisterProgram.Run, StructuredProgram.State.withPC,
    StackRoutines.copyStacks, h0, List.append_nil] using h

theorem prepareB_eval (F S : List (List ℕ)) (H : List ℕ) (d : State 15 16)
    (hcore : d.stacks 9 = ExecCoreChildProgram.clauseCode H)
    (hselected : d.stacks 12 = ExecCoreChildProgram.formulaCode S)
    (hsource : d.stacks 13 = ExecCoreChildProgram.formulaCode F)
    (hready : ExecCoreChildProgram.InputReady d) :
    ∃ t ≤ 430 * ExecCoreChildProgram.inputVolume F S H, ∃ e : State 15 16,
      Eval prepareB t d e ∧ ExecCoreChildProgram.InputReady e ∧
      e.stacks 9 = ExecCoreChildProgram.clauseCode H ∧
      e.stacks 12 = ExecCoreChildProgram.formulaCode S ∧
      e.stacks 13 = ExecCoreChildProgram.formulaCode
        (negatedUnits SubexpFrontend.negateCode H ++ F) := by
  let a : State 15 16 :=
    ⟨readRegs d.regs 0 1 none, Function.update d.stacks 0 (d.stacks 9)⟩
  let small : State 10 8 := ⟨a.regs ∘ unitRegister, a.stacks ∘ unitStack⟩
  have hl0 : small.stacks 0 = NegatedCoreProgram.clauseCode H := by
    simpa [small, a, unitStack, NegatedCoreProgram.clauseCode,
      ExecCoreChildProgram.clauseCode, SubexpTautologyProgram.encodedClause,
      ExecCleanLiteralsProgram.clauseCode] using hcore
  have hl2 : small.stacks 2 = NegatedCoreProgram.formulaCode F := by
    change small.stacks 2 = Encoding.encodeList ExecCleanLiteralsProgram.clauseCode F
    change d.stacks 13 = Encoding.encodeList ExecCleanLiteralsProgram.clauseCode F at hsource
    simpa [small, a, unitStack] using hsource
  have hl1 : small.stacks 1 = [] := by
    simpa [small, a, unitStack] using hready 1 (by decide) (by decide) (by decide)
  have hlclean : ExecLiteralDedupProgram.Clean small := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    all_goals
      simp only [small, Function.comp_apply, unitStack, a]
      first
      | exact hready 2 (by decide) (by decide) (by decide)
      | exact hready 3 (by decide) (by decide) (by decide)
      | exact hready 4 (by decide) (by decide) (by decide)
      | exact hready 5 (by decide) (by decide) (by decide)
      | exact hready 6 (by decide) (by decide) (by decide)
  obtain ⟨b, hbout, hbclean, t, ht, htrace⟩ :=
    NegatedCoreProgram.program_runsIn H F small hl0 hl2 hl1 hlclean
  have ha : embedState unitRegister unitStack a small = a := by
    apply embedState_eq_of_ports _ _ _ _ _ unitRegister_injective unitStack_injective
    · intro i; rfl
    · intro i _; rfl
    · intro i; rfl
    · intro i _; rfl
  let e := embedState unitRegister unitStack a b
  have he := eval_call_lifted NegatedCoreProgram.program unitRegister unitStack a
    unitRegister_injective unitStack_injective htrace
  rw [ha] at he
  have heport (i : Fin 8) : e.stacks (unitStack i) = b.stacks i :=
    embedState_stack _ _ _ _ unitStack_injective i
  have heready : ExecCoreChildProgram.InputReady e := by
    intro i hi9 hi12 hi13
    by_cases hi : ∃ j, unitStack j = i
    · obtain ⟨j, rfl⟩ := hi
      exact (heport j).trans (hbclean j (fun hj => hi13 (hj ▸ rfl)))
    · have hi0 : i ≠ 0 := fun h => hi ⟨0, h.symm⟩
      rw [embedState_stack_frame _ _ _ _ _ hi]
      simpa [a, hi0] using hready i hi9 hi12 hi13
  have he9 : e.stacks 9 = ExecCoreChildProgram.clauseCode H := by
    rw [embedState_stack_frame _ _ _ _ _ (by decide)]
    simpa [a] using hcore
  have he12 : e.stacks 12 = ExecCoreChildProgram.formulaCode S := by
    rw [embedState_stack_frame _ _ _ _ _ (by decide)]
    simpa [a] using hselected
  have he13 : e.stacks 13 = ExecCoreChildProgram.formulaCode
      (negatedUnits SubexpFrontend.negateCode H ++ F) := by
    exact (heport 2).trans hbout
  have hcopy := copyCore_eval d (hready 0 (by decide) (by decide) (by decide))
    (hready 10 (by decide) (by decide) (by decide))
  refine ⟨7 * (d.stacks 9).length + 5 + t, ?_, e,
    hcopy.seq he, heready, he9, he12, he13⟩
  rw [hcore]
  change t ≤ 417 * ((ExecCoreChildProgram.clauseCode H).length + 1) at ht
  unfold ExecCoreChildProgram.inputVolume
  omega

theorem preparedB_volume_le (F S : List (List ℕ)) (H : List ℕ) :
    ExecPetalChildProgram.inputVolume
        (negatedUnits SubexpFrontend.negateCode H ++ F) S H ≤
      5 * ExecCoreChildProgram.inputVolume F S H := by
  have h := NegatedCoreProgram.output_length_le H F
  change (ExecCoreChildProgram.formulaCode
      (negatedUnits SubexpFrontend.negateCode H ++ F)).length ≤
    (ExecCoreChildProgram.formulaCode F).length +
      8 * (ExecCoreChildProgram.clauseCode H).length at h
  unfold ExecPetalChildProgram.inputVolume ExecCoreChildProgram.inputVolume
  dsimp only [ExecPetalChildProgram.formulaCode, ExecPetalChildProgram.clauseCode,
    ExecCoreChildProgram.formulaCode, ExecCoreChildProgram.clauseCode] at h ⊢
  omega

theorem resultB_length_le (F S : List (List ℕ)) (H : List ℕ) :
    (ExecCoreChildProgram.formulaCode (resultB SubexpFrontend.negateCode F S H)).length ≤
      5 * ExecCoreChildProgram.inputVolume F S H := by
  have h := ExecPetalChildProgram.result_length_le
    (negatedUnits SubexpFrontend.negateCode H ++ F) S H
  exact (Nat.le_add_right _ 1).trans (h.trans (preparedB_volume_le F S H))

theorem commandB_eval (F S : List (List ℕ)) (H : List ℕ) (d : State 15 16)
    (hcore : d.stacks 9 = ExecCoreChildProgram.clauseCode H)
    (hselected : d.stacks 12 = ExecCoreChildProgram.formulaCode S)
    (hsource : d.stacks 13 = ExecCoreChildProgram.formulaCode F)
    (hready : ExecCoreChildProgram.InputReady d) :
    ∃ t ≤ 500000 * (ExecCoreChildProgram.inputVolume F S H) ^ 2, ∃ e : State 15 16,
      Eval commandB t d e ∧ SubexpNormalizationProgram.Ready e ∧
      e.stacks 13 = ExecCoreChildProgram.formulaCode
        (resultB SubexpFrontend.negateCode F S H) := by
  obtain ⟨t, ht, a, ha, haready, ha9, ha12, ha13⟩ :=
    prepareB_eval F S H d hcore hselected hsource hready
  obtain ⟨u, hu, e, he, heready, he13⟩ := ExecPetalChildProgram.command_eval
    (negatedUnits SubexpFrontend.negateCode H ++ F) S H a ha9 ha12 ha13 haready
  refine ⟨t + u, ?_, e, ha.seq he, heready, he13⟩
  have hvol := preparedB_volume_le F S H
  have hsq := Nat.pow_le_pow_left hvol 2
  have hv : 1 ≤ ExecCoreChildProgram.inputVolume F S H := by
    unfold ExecCoreChildProgram.inputVolume
    omega
  nlinarith [Nat.mul_le_mul_left (ExecCoreChildProgram.inputVolume F S H) hv]

theorem programB_runsIn (F S : List (List ℕ)) (H : List ℕ) (d : State 15 16)
    (hcore : d.stacks 9 = ExecCoreChildProgram.clauseCode H)
    (hselected : d.stacks 12 = ExecCoreChildProgram.formulaCode S)
    (hsource : d.stacks 13 = ExecCoreChildProgram.formulaCode F)
    (hready : ExecCoreChildProgram.InputReady d) :
    ∃ e : State 15 16, SubexpNormalizationProgram.Ready e ∧
      e.stacks 13 = ExecCoreChildProgram.formulaCode
        (resultB SubexpFrontend.negateCode F S H) ∧
      RunsIn programB (600000 * (ExecCoreChildProgram.inputVolume F S H) ^ 2)
        (d.withPC (some programB.entry)) (e.withPC none) := by
  obtain ⟨t, ht, e, he, heready, he13⟩ := commandB_eval F S H d hcore hselected hsource hready
  refine ⟨e, heready, he13, t + 1, ?_, compiled_halt_trace he 13 13⟩
  have hv : 0 < ExecCoreChildProgram.inputVolume F S H := by
    unfold ExecCoreChildProgram.inputVolume
    omega
  have hp := pow_pos hv 2
  omega

open ExecBranchControllerSupport

private theorem loaded_ready (regs : Regs) (front : Front) :
    ExecCoreChildProgram.InputReady (loaded regs front) := by
  intro i h9 h12 h13
  fin_cases i <;> first | exact False.elim (h9 rfl) | exact False.elim (h12 rfl) |
    exact False.elim (h13 rfl) | rfl

theorem command_eval (regs : Regs) (pending header : List Bool)
    (F S : List (List ℕ)) (H : List ℕ) :
    ∃ t ≤ 610000 * (ExecCoreChildProgram.inputVolume F S H) ^ 2,
      Eval command t (inputState regs pending header F S H)
        (outputState pending header F S H) := by
  let f0 := inputFront pending header F S H
  let wordA := ExecCoreChildProgram.formulaCode (ExecCoreChildProgram.result F S H)
  let wordB := ExecCoreChildProgram.formulaCode (resultB SubexpFrontend.negateCode F S H)
  obtain ⟨a, haReady, haOut, t, ht, ha⟩ :=
    ExecCoreChildProgram.program_runsIn F S H (loaded (reset regs) f0) rfl rfl rfl
      (loaded_ready (reset regs) f0)
  have haEq : a = ExecClauseFiltersProgram.state a.regs [] [] [] wordA [] [] := by
    simpa only [haOut] using ExecClauseFiltersProgram.ready_eq_state a haReady
  rw [haEq] at ha
  have hA := buildChild_eval ExecCoreChildProgram.program 0 regs f0 wordA a.regs ha
  simp only [show outputPort 0 = 2 from rfl, show f0 2 = [] from rfl, List.append_nil] at hA
  let ra := emittedRegs (reset a.regs)
  let fa : Front := Function.update f0 2 (ExecWorklistProgram.record wordA)
  obtain ⟨b, hbReady, hbOut, u, hu, hb⟩ :=
    programB_runsIn F S H (loaded (reset ra) fa) rfl rfl rfl (loaded_ready (reset ra) fa)
  have hbEq : b = ExecClauseFiltersProgram.state b.regs [] [] [] wordB [] [] := by
    simpa only [hbOut] using ExecClauseFiltersProgram.ready_eq_state b hbReady
  rw [hbEq] at hb
  have hB := buildChild_eval programB 1 ra fa wordB b.regs hb
  simp only [show outputPort 1 = 3 from rfl, show fa 3 = [] from rfl, List.append_nil] at hB
  let rb := emittedRegs (reset b.regs)
  let fb : Front := Function.update fa 3 (ExecWorklistProgram.record wordB)
  have hclean := cleanInputs_eval rb fb
  have hreset := RegisterResetProgram.all_eval (idle (reset rb) (cleanFront fb))
  have hfinal : cleanFront fb = outputFront pending header wordA wordB := by
    funext i
    fin_cases i <;> simp [cleanFront, fb, fa, f0, inputFront, outputFront]
  have hfull := hA.seq (hB.seq (hclean.seq hreset))
  rw [hfinal] at hfull
  change Eval command _ (inputState regs pending header F S H)
    (outputState pending header F S H) at hfull
  refine ⟨_, ?_, hfull⟩
  let V := ExecCoreChildProgram.inputVolume F S H
  have hv : 1 ≤ V := by dsimp [V, ExecCoreChildProgram.inputVolume]; omega
  have hsq : V ≤ V ^ 2 := by nlinarith [Nat.mul_le_mul_left V hv]
  have hsum : (ExecCoreChildProgram.formulaCode F).length +
      (ExecCoreChildProgram.clauseCode H).length +
      (ExecCoreChildProgram.formulaCode S).length ≤ V := by
    dsimp [V, ExecCoreChildProgram.inputVolume]
    omega
  have hlenA : wordA.length ≤ V := by
    have h := ExecCoreChildProgram.result_length_le F S H
    dsimp [wordA, V, ExecCoreChildProgram.inputVolume]
    omega
  have hlenB : wordB.length ≤ 5 * V := resultB_length_le F S H
  have hload0 : loadCost f0 ≤ 7 * V + 15 := by
    change 7 * ((ExecCoreChildProgram.formulaCode F).length +
      (ExecCoreChildProgram.clauseCode H).length +
      (ExecCoreChildProgram.formulaCode S).length) + 15 ≤ _
    omega
  have hloadA : loadCost fa = loadCost f0 := by simp [loadCost, fa]
  have hcleanup : 2 * ((fb 4).length + (fb 5).length + (fb 6).length) + 9 ≤ 2 * V + 9 := by
    change 2 * ((ExecCoreChildProgram.formulaCode F).length +
      (ExecCoreChildProgram.clauseCode H).length +
      (ExecCoreChildProgram.formulaCode S).length) + 9 ≤ _
    omega
  change t ≤ 3300 * V ^ 2 at ht
  change u ≤ 600000 * V ^ 2 at hu
  change loadCost f0 + (t + (8 * wordA.length + 10)) +
    (loadCost fa + (u + (8 * wordB.length + 10)) +
      (2 * ((fb 4).length + (fb 5).length + (fb 6).length) + 9 + 15)) ≤ 610000 * V ^ 2
  rw [hloadA]
  nlinarith

theorem program_runsIn_q684_oai (regs : Regs) (pending header : List Bool)
    (F S : List (List ℕ)) (H : List ℕ) :
    RunsIn program (620000 * (ExecCoreChildProgram.inputVolume F S H) ^ 2)
      ((inputState regs pending header F S H).withPC (some program.entry))
      ((outputState pending header F S H).withPC none) := by
  obtain ⟨t, ht, he⟩ := command_eval regs pending header F S H
  refine ⟨t + 1, ?_, compiled_halt_trace he 4 2⟩
  have hv : 0 < ExecCoreChildProgram.inputVolume F S H := by
    unfold ExecCoreChildProgram.inputVolume
    omega
  have hp := pow_pos hv 2
  omega

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.DisjointBranchProgram
end

theorem solution : type_of% @OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.DisjointBranchProgram.program_runsIn_q684_oai := @OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.DisjointBranchProgram.program_runsIn_q684_oai
