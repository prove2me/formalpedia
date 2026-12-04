-- Prove2me | solution 1 for OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.replace_eval
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T17:44:38.927152+00:00
-- url     : https://prove2.me/submissions/a0ccd940-6908-4731-b3cd-89b8a4e2ad17

import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Ring.GeomSum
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
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Int.Star
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Induction
import Mathlib.Data.List.MinMax
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Rat.Cast.Order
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
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_a8.hex_e7.Def_SubexponentialSAT
import Definitions.hex_3d.hex_a0.Def_OAIQ684E004
import Theorems.hex_6d.hex_2c.Thm_OAI_Algorithms_SubexponentialSAT_SqrtLogSpace_DisjointReuse_ParametersProgram_multiply_eval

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

namespace RunsIn

variable {α : Type u} {step : α → Option α} {n m : ℕ} {a b c : α}

theorem mono (h : RunsIn step n a b) (hn : n ≤ m) : RunsIn step m a b := by
  obtain ⟨t, ht, tr⟩ := h
  exact ⟨t, ht.trans hn, tr⟩

theorem trans (h₁ : RunsIn step n a b) (h₂ : RunsIn step m b c) :
    RunsIn step (n + m) a c := by
  obtain ⟨t₁, ht₁, tr₁⟩ := h₁
  obtain ⟨t₂, ht₂, tr₂⟩ := h₂
  exact ⟨t₁ + t₂, Nat.add_le_add ht₁ ht₂, tr₁.trans tr₂⟩

end RunsIn

end SubexponentialSAT.Computation

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_BinaryArithmetic
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BinaryPrograms.Add.roundRegisters_sum _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.dyadicWord_value _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Filter.keep_clauseCode _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Arithmetic on explicit little-endian bit lists

Natural numbers occur in the specification and in theorems about trace lengths.
The data routines inspect Boolean values and list constructors only.
-/

namespace SubexponentialSAT.BinaryArithmetic

theorem fullAdder_correct (a b c : Bool) :
    bitVal (sumBit a b c) + 2 * bitVal (carryBit a b c) =
      bitVal a + bitVal b + bitVal c := by
  cases a <;> cases b <;> cases c <;> decide

theorem toNat_carryAdd (c : Bool) (ys : List Bool) :
    toNat (carryAdd c ys) = toNat ys + bitVal c := by
  induction ys generalizing c with
  | nil => cases c <;> simp [carryAdd, bitVal]
  | cons b bs ih =>
      simp only [carryAdd, toNat_cons, ih]
      have h := fullAdder_correct false b c
      simp only [bitVal_false, zero_add] at h
      omega

theorem toNat_addCarry (c : Bool) (xs ys : List Bool) :
    toNat (addCarry c xs ys) = toNat xs + toNat ys + bitVal c := by
  induction xs generalizing c ys with
  | nil => simp [addCarry, toNat_carryAdd]
  | cons a xs ih =>
      cases ys with
      | nil =>
          simp only [addCarry, toNat_cons, ih, toNat_nil]
          have h := fullAdder_correct a false c
          simp only [bitVal_false, add_zero] at h
          omega
      | cons b ys =>
          simp only [addCarry, toNat_cons, ih]
          have h := fullAdder_correct a b c
          omega

@[simp]
theorem toNat_add (xs ys : List Bool) :
    toNat (add xs ys) = toNat xs + toNat ys := by
  simp [add, toNat_addCarry]

theorem length_carryAdd (c : Bool) (ys : List Bool) :
    (carryAdd c ys).length ≤ ys.length + 1 := by
  induction ys generalizing c with
  | nil => cases c <;> simp [carryAdd]
  | cons b bs ih =>
      simp only [carryAdd, List.length_cons]
      have h := ih (carryBit false b c)
      omega

theorem length_addCarry (c : Bool) (xs ys : List Bool) :
    (addCarry c xs ys).length ≤ max xs.length ys.length + 1 := by
  induction xs generalizing c ys with
  | nil => simpa [addCarry] using length_carryAdd c ys
  | cons a xs ih =>
      cases ys with
      | nil =>
          simp only [addCarry, List.length_cons, List.length_nil, Nat.max_zero]
          have h := ih (carryBit a false c) []
          simp only [List.length_nil, Nat.max_zero] at h
          omega
      | cons b ys =>
          simp only [addCarry, List.length_cons]
          have h := ih (carryBit a b c) ys
          omega

theorem length_add (xs ys : List Bool) :
    (add xs ys).length ≤ max xs.length ys.length + 1 :=
  length_addCarry false xs ys

open SubexponentialSAT.Computation

/-! A fixed finite TM2 program implementing exactly those adder blocks. -/

/-! Source-level bit-event traces for the recursive multiplication routine.
The lists below record inspections, Boolean gates, and constructed list cells.
They are not asserted to be PrimitiveMachine execution traces. -/

end SubexponentialSAT.BinaryArithmetic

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

theorem linkInto_leftCode {r' s' m : ℕ} (p : Program r s l) (q : Program r' s' m)
    (registerP : Fin r → Fin R) (stackP : Fin s → Fin S)
    (registerQ : Fin r' → Fin R) (stackQ : Fin s' → Fin S) :
    CodeEmbedding p (linkInto p q registerP stackP registerQ stackQ)
      registerP stackP (Fin.castAdd m) (some (Fin.natAdd l q.entry)) := by
  intro pc
  simp []

theorem linkInto_rightCode {r' s' m : ℕ} (p : Program r s l) (q : Program r' s' m)
    (registerP : Fin r → Fin R) (stackP : Fin s → Fin S)
    (registerQ : Fin r' → Fin R) (stackQ : Fin s' → Fin S) :
    CodeEmbedding q (linkInto p q registerP stackP registerQ stackQ)
      registerQ stackQ (Fin.natAdd l) none := by
  intro pc
  simp []

theorem link_left_trace {m : ℕ} (p : Program r s l) (q : Program r s m)
    {n : ℕ} {a b : Cfg r s l} (h : Trace p n a b) :
    Trace (link p q) n
      (relabelCfg (Fin.castAdd m) (some (Fin.natAdd l q.entry)) a)
      (relabelCfg (Fin.castAdd m) (some (Fin.natAdd l q.entry)) b) := by
  let frame := relabelCfg (Fin.castAdd m) (some (Fin.natAdd l q.entry)) a
  simpa only [embedCfg_id] using
    relocate_trace p (link p q) id id (Fin.castAdd m)
      (some (Fin.natAdd l q.entry)) frame Function.injective_id Function.injective_id
      (linkInto_leftCode p q id id id id) h

theorem link_right_trace {m : ℕ} (p : Program r s l) (q : Program r s m)
    {n : ℕ} {a b : Cfg r s m} (h : Trace q n a b) :
    Trace (link p q) n
      (relabelCfg (Fin.natAdd l) none a) (relabelCfg (Fin.natAdd l) none b) := by
  let frame := relabelCfg (Fin.natAdd l) none a
  simpa only [embedCfg_id] using
    relocate_trace q (link p q) id id (Fin.natAdd l) none frame
      Function.injective_id Function.injective_id (linkInto_rightCode p q id id id id) h

/-- No dispatcher or subroutine oracle is added: the replaced halt itself is
the one-step return jump, so the composed trace length is exactly the sum. -/
theorem link_trace {m : ℕ} (p : Program r s l) (q : Program r s m)
    {n₁ n₂ : ℕ} {a b : Cfg r s l} {c : Cfg r s m}
    (hp : Trace p n₁ a b) (hb : b.pc = none)
    (hq : Trace q n₂ (enter q b) c) :
    Trace (link p q) (n₁ + n₂)
      (relabelCfg (Fin.castAdd m) (some (Fin.natAdd l q.entry)) a)
      (relabelCfg (Fin.natAdd l) none c) := by
  have boundary : relabelCfg (Fin.castAdd m) (some (Fin.natAdd l q.entry)) b =
      relabelCfg (Fin.natAdd l) none (enter q b) := by
    simp [relabelCfg, relocatePc, hb]
  have hp' := link_left_trace p q hp
  rw [boundary] at hp'
  exact hp'.trans (link_right_trace p q hq)

theorem link_runsIn {m : ℕ} (p : Program r s l) (q : Program r s m)
    {n₁ n₂ : ℕ} {a b : Cfg r s l} {c : Cfg r s m}
    (hp : RunsIn p n₁ a b) (hb : b.pc = none)
    (hq : RunsIn q n₂ (enter q b) c) :
    RunsIn (link p q) (n₁ + n₂)
      (relabelCfg (Fin.castAdd m) (some (Fin.natAdd l q.entry)) a)
      (relabelCfg (Fin.natAdd l) none c) := by
  obtain ⟨i, hi, hpi⟩ := hp
  obtain ⟨j, hj, hqj⟩ := hq
  exact ⟨i + j, Nat.add_le_add hi hj, link_trace p q hpi hb hqj⟩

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
-- module Solutions.OAIQ684.SubexponentialSAT_BinaryPrograms
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.compiled_exit _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.compiled_site _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.addService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.doneExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.errorExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.mulService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushService_halt _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code0 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code1 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code2 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code3 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code4 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Fixed-control programs for binary arithmetic

Operands, their widths, and moduli are data. None of the programs in this file
have a control-state set depending on an operand length or numeric parameter.
-/

namespace SubexponentialSAT.BinaryPrograms

open SubexponentialSAT.BinaryArithmetic
open SubexponentialSAT.Computation

theorem fastCarry_eq (a b c : Bool) : fastCarry a b c = carryBit a b c := by
  cases a <;> cases b <;> cases c <;> decide

namespace Add

theorem round_left (r : Regs) (a : Bool) (xs ys out : List Bool) :
    Trace (SubexponentialSAT.BitProgram.step program) 9
      (cfg (some 0) r (a :: xs) ys out)
      (cfg (some 0) (roundRegisters r (some a) ys.head?)
        xs ys.tail (sumBit a (ys.headD false) (r 0) :: out)) := by
  apply Trace.of_iterate
  cases ys <;>
    simp [Function.iterate_succ_apply, SubexponentialSAT.BitProgram.step, SubexponentialSAT.BitProgram.execInstr,
      program, cfg, roundRegisters, readRegisters, SubexponentialSAT.BitProgram.readRegs, sumBit]

theorem round_right (r : Regs) (b : Bool) (ys out : List Bool) :
    Trace (SubexponentialSAT.BitProgram.step program) 10
      (cfg (some 0) r [] (b :: ys) out)
      (cfg (some 0) (roundRegisters r none (some b))
        [] ys (sumBit false b (r 0) :: out)) := by
  apply Trace.of_iterate
  simp [Function.iterate_succ_apply, SubexponentialSAT.BitProgram.step, SubexponentialSAT.BitProgram.execInstr,
    program, cfg, roundRegisters, readRegisters, SubexponentialSAT.BitProgram.readRegs, sumBit]

theorem finish (r : Regs) (out : List Bool) :
    SubexponentialSAT.BitProgram.RunsIn program 7 (cfg (some 0) r [] [] out)
      (cfg none (readRegisters r none none) [] []
        (if r 0 then true :: out else out)) := by
  cases hc : r 0 with
  | false =>
      refine ⟨6, by decide, ?_⟩
      apply Trace.of_iterate
      simp [Function.iterate_succ_apply, SubexponentialSAT.BitProgram.step, SubexponentialSAT.BitProgram.execInstr,
        program, cfg, readRegisters, SubexponentialSAT.BitProgram.readRegs, hc]
  | true =>
      refine ⟨7, le_rfl, ?_⟩
      apply Trace.of_iterate
      simp [Function.iterate_succ_apply, SubexponentialSAT.BitProgram.step, SubexponentialSAT.BitProgram.execInstr,
        program, cfg, readRegisters, SubexponentialSAT.BitProgram.readRegs, hc]

theorem run_right (r : Regs) (ys out : List Bool) :
    ∃ rf : Regs, SubexponentialSAT.BitProgram.RunsIn program (10 * (ys.length + 1))
      (cfg (some 0) r [] ys out)
      (cfg none rf [] [] ((carryAdd (r 0) ys).reverse ++ out)) := by
  induction ys generalizing r out with
  | nil =>
      refine ⟨readRegisters r none none, ?_⟩
      have h := (finish r out).mono (show 7 ≤ 10 * (([] : List Bool).length + 1) by decide)
      cases hc : r 0 <;> simpa [carryAdd, hc] using h
  | cons b ys ih =>
      obtain ⟨rf, hr⟩ := ih (roundRegisters r none (some b))
        (sumBit false b (r 0) :: out)
      have hs : SubexponentialSAT.BitProgram.RunsIn program 10
          (cfg (some 0) r [] (b :: ys) out)
          (cfg (some 0) (roundRegisters r none (some b))
            [] ys (sumBit false b (r 0) :: out)) :=
        ⟨10, le_rfl, round_right r b ys out⟩
      refine ⟨rf, ?_⟩
      have ht := hs.trans hr
      have hcost : 10 + 10 * (ys.length + 1) =
          10 * ((b :: ys).length + 1) := by simp; omega
      rw [hcost] at ht
      simpa [carryAdd, roundRegisters_carry, fastCarry_eq, List.reverse_cons,
        List.append_assoc] using ht

/-- A complete execution to the halted state, for arbitrary operand lengths. -/
theorem run (r : Regs) (xs ys out : List Bool) :
    ∃ rf : Regs, SubexponentialSAT.BitProgram.RunsIn program (10 * (max xs.length ys.length + 1))
      (cfg (some 0) r xs ys out)
      (cfg none rf [] [] ((addCarry (r 0) xs ys).reverse ++ out)) := by
  induction xs generalizing r ys out with
  | nil => simpa [addCarry] using run_right r ys out
  | cons a xs ih =>
      obtain ⟨rf, hr⟩ := ih (roundRegisters r (some a) ys.head?) ys.tail
        (sumBit a (ys.headD false) (r 0) :: out)
      have hs : SubexponentialSAT.BitProgram.RunsIn program 10
          (cfg (some 0) r (a :: xs) ys out)
          (cfg (some 0) (roundRegisters r (some a) ys.head?)
            xs ys.tail (sumBit a (ys.headD false) (r 0) :: out)) :=
        ⟨9, by decide, round_left r a xs ys out⟩
      refine ⟨rf, ?_⟩
      have ht := hs.trans hr
      have hcost : 10 + 10 * (max xs.length ys.tail.length + 1) =
          10 * (max (a :: xs).length ys.length + 1) := by
        cases ys <;> simp [max_add_add_right] <;> omega
      rw [hcost] at ht
      cases ys <;>
        simpa [addCarry, roundRegisters_carry, fastCarry_eq, List.reverse_cons,
          List.append_assoc, max_add_add_right] using ht

theorem littleEndian_run (r : Regs) (xs ys : List Bool) :
    ∃ rf : Regs, SubexponentialSAT.BitProgram.RunsIn littleEndianProgram
      (16 * (max xs.length ys.length + 1))
      ⟨some 0, r, stackState xs ys []⟩
      ⟨none, rf, stackState (addCarry (r 0) xs ys) [] []⟩ := by
  obtain ⟨rf, hr⟩ := run r xs ys []
  let word := addCarry (r 0) xs ys
  let reverseProgram :=
    SubexponentialSAT.StackRoutines.transferProgram (2 : Fin 3) 0 (1 : Fin 8) 3
  have ht := SubexponentialSAT.StackRoutines.transferProgram_trace (2 : Fin 3) 0 (1 : Fin 8) 3
    (by decide) (by decide) rf (stackState [] [] word.reverse)
  have hh := SubexponentialSAT.StackRoutines.halt_after_trace reverseProgram ht 3 rfl rfl
  have hs : SubexponentialSAT.BitProgram.RunsIn reverseProgram (3 * word.length + 3)
      (SubexponentialSAT.ProgramLinking.enter reverseProgram (cfg none rf [] [] word.reverse))
      ⟨none, SubexponentialSAT.BitProgram.readRegs rf 1 3 none, stackState word [] []⟩ := by
    refine ⟨3 * word.reverse.length + 2 + 1, by simp, ?_⟩
    simpa [SubexponentialSAT.StackRoutines.transferResult, SubexponentialSAT.StackRoutines.transferStacks,
      SubexponentialSAT.ProgramLinking.enter, cfg, reverseProgram,
      SubexponentialSAT.StackRoutines.transferProgram] using hh
  have hr' : SubexponentialSAT.BitProgram.RunsIn program (10 * (max xs.length ys.length + 1))
      (cfg (some 0) r xs ys []) (cfg none rf [] [] word.reverse) := by
    simpa [word] using hr
  have hc := SubexponentialSAT.ProgramLinking.link_runsIn program reverseProgram hr' rfl hs
  have hlen := length_addCarry (r 0) xs ys
  refine ⟨SubexponentialSAT.BitProgram.readRegs rf 1 3 none, ?_⟩
  apply SubexponentialSAT.Computation.RunsIn.mono ?_ (show
      10 * (max xs.length ys.length + 1) + (3 * word.length + 3) ≤
        16 * (max xs.length ys.length + 1) by dsimp [word]; omega)
  simpa [littleEndianProgram, reverseProgram, SubexponentialSAT.ProgramLinking.relabelCfg,
    SubexponentialSAT.ProgramLinking.relocatePc, SubexponentialSAT.StackRoutines.transferProgram, cfg] using hc

end Add

end SubexponentialSAT.BinaryPrograms

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_StructuredCalls
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.size_forCmd _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_found _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_payload _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_present _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_source _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_state _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_tag _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.addService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.doneExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.errorExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.mulService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushService_halt _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code0 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code1 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code2 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code3 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code4 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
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
-- module Solutions.OAIQ684.SubexponentialSAT_ArithmeticCalls
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.size_forCmd _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_stack_self _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_one _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_three _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_two _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_zero _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_equivalent _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_reverse _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_stacks _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_strict _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_found _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_payload _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_present _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_source _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_state _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_tag _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.dyadicWord_value _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Filter.keep_clauseCode _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.addService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.doneExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.errorExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.mulService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushService_halt _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code0 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code1 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code2 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code3 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code4 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Source-preserving arithmetic calls on fixed Boolean-stack ports

Operands are copied into distinct work ports before the actual finite adder or
multiplier runs. The source ports may coincide. The only final stack change is
the output word; every work port is restored to its incoming empty state.
-/

namespace SubexponentialSAT.ArithmeticCalls

open BitProgram StructuredCalls

theorem copyAt_eval {S : ℕ} (source target scratch : Fin S) (d : Data S)
    (hst : source ≠ target) (hss : source ≠ scratch) (hts : scratch ≠ target)
    (ht : d.stacks target = []) (hs : d.stacks scratch = []) :
    Eval (copyAt source target scratch) (7 * (d.stacks source).length + 5)
      d (afterCopy source target d) := by
  have h := ListRegisterProgram.copy_run source target scratch (0 : Fin 8) 1
    hst hss hts (by decide) d.regs d.stacks hs
  apply Eval.call
  simpa [afterCopy, ListRegisterProgram.Run, StructuredProgram.State.withPC,
    StackRoutines.copyStacks, ht] using h

theorem addPorts_injective {S : ℕ} (p : Ports S) : Function.Injective (addPorts p) := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    simp_all [addPorts, p.work.injective.eq_iff, p.work_ne_out]

private theorem copy_add_ready {S : ℕ} (p : Ports S) (d : Data S) :
    afterCopy p.right (p.work 1) (afterCopy p.left p.out d) = addReady p d := by
  simp [afterCopy, addReady, StackRoutines.readRegs_reset, p.out_ne_right.symm]

private theorem embed_add_start {S : ℕ} (p : Ports S) (d : Data S) (hv : Valid p d) :
    embedState id (addPorts p) d
      ⟨(addReady p d).regs,
        BinaryPrograms.Add.stackState (d.stacks p.left) (d.stacks p.right) []⟩ =
      addReady p d := by
  apply embedState_eq_of_ports id (addPorts p) d _ _ Function.injective_id (addPorts_injective p)
  · intro i; rfl
  · intro i hi; exact (hi ⟨i, rfl⟩).elim
  · intro i
    fin_cases i <;> simp [addReady, addPorts, BinaryPrograms.Add.stackState,
      p.work.injective.eq_iff, p.work_ne_out, hv.2]
  · intro i hi
    have ho : i ≠ p.out := fun h => hi ⟨0, h.symm⟩
    have h1 : i ≠ p.work 1 := fun h => hi ⟨1, h.symm⟩
    simp [addReady, ho, h1]

private theorem embed_add_finish {S : ℕ} (p : Ports S) (d : Data S) (hv : Valid p d)
    (rf : Fin 8 → Bool) (word : List Bool) :
    embedState id (addPorts p) d
      ⟨rf, BinaryPrograms.Add.stackState word [] []⟩ =
      (⟨rf, Function.update d.stacks p.out word⟩ : Data S) := by
  apply embedState_eq_of_ports id (addPorts p) d _ _ Function.injective_id (addPorts_injective p)
  · intro i; rfl
  · intro i hi; exact (hi ⟨i, rfl⟩).elim
  · intro i
    fin_cases i <;> simp [addPorts, BinaryPrograms.Add.stackState, p.work_ne_out, hv.2]
  · intro i hi
    have ho : i ≠ p.out := fun h => hi ⟨0, h.symm⟩
    simp [ho]

/-- Source-preserving binary addition, with an explicit carry reset before
the verified little-endian adder. -/
theorem addAt_eval {S : ℕ} (p : Ports S) (d : Data S) (hv : Valid p d) :
    ∃ (t : ℕ) (rf : Fin 8 → Bool) (word : List Bool),
      Eval (addAt p) t d ⟨rf, Function.update d.stacks p.out word⟩ ∧
      BinaryArithmetic.toNat word =
        BinaryArithmetic.toNat (d.stacks p.left) + BinaryArithmetic.toNat (d.stacks p.right) ∧
      word.length ≤ (d.stacks p.left).length + (d.stacks p.right).length + 1 ∧
      t ≤ 100 * ((d.stacks p.left).length + (d.stacks p.right).length + 1) ^ 2 := by
  let first := afterCopy p.left p.out d
  have hleft := copyAt_eval p.left p.out (p.work 3) d
    p.out_ne_left.symm (left_ne_work p 3) (p.work_ne_out 3) hv.1 (hv.2 3)
  have hrightWord : first.stacks p.right = d.stacks p.right := by
    simp [first, afterCopy, p.out_ne_right.symm]
  have hright := copyAt_eval p.right (p.work 1) (p.work 3) first
    (right_ne_work p 1) (right_ne_work p 3)
    (by simp [p.work.injective.eq_iff])
    (by simp [first, afterCopy, p.work_ne_out, hv.2])
    (by simp [first, afterCopy, p.work_ne_out, hv.2])
  rw [hrightWord] at hright
  change Eval _ _ first
    (afterCopy p.right (p.work 1) (afterCopy p.left p.out d)) at hright
  rw [copy_add_ready] at hright
  have hcarry : Eval (.base (.atom (.set 0 false))) 1 (addReady p d) (addReady p d) := by
    have he : (StructuredProgram.Atom.set 0 false).eval (addReady p d) = addReady p d := by
      simp [StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
        StructuredProgram.State.ofCfg, execInstr,
        addReady, readRegs ]
    simpa only [he] using Eval.base
      (StructuredProgram.Eval.atom (StructuredProgram.Atom.set 0 false) (addReady p d))
  let word := BinaryArithmetic.add (d.stacks p.left) (d.stacks p.right)
  obtain ⟨rf, t, htime, htrace⟩ := BinaryPrograms.Add.littleEndian_run (addReady p d).regs
    (d.stacks p.left) (d.stacks p.right)
  have hw : BinaryArithmetic.addCarry ((addReady p d).regs 0)
      (d.stacks p.left) (d.stacks p.right) = word := by
    simp [addReady, readRegs, word, BinaryArithmetic.add]
  rw [hw] at htrace
  have hcall := eval_call_lifted BinaryPrograms.Add.littleEndianProgram id (addPorts p) d
    Function.injective_id (addPorts_injective p)
    (a := ⟨(addReady p d).regs,
      BinaryPrograms.Add.stackState (d.stacks p.left) (d.stacks p.right) []⟩)
    (b := ⟨rf, BinaryPrograms.Add.stackState word [] []⟩) htrace
  rw [embed_add_start p d hv, embed_add_finish p d hv] at hcall
  refine ⟨(7 * (d.stacks p.left).length + 5) +
      ((7 * (d.stacks p.right).length + 5) + (1 + t)), rf, word,
    hleft.seq (hright.seq (hcarry.seq hcall)), BinaryArithmetic.toNat_add _ _, ?_, ?_⟩
  · have hlen := BinaryArithmetic.length_add (d.stacks p.left) (d.stacks p.right)
    dsimp [word]
    have hm : max (d.stacks p.left).length (d.stacks p.right).length ≤
        (d.stacks p.left).length + (d.stacks p.right).length := by omega
    omega
  · have hm : max (d.stacks p.left).length (d.stacks p.right).length ≤
        (d.stacks p.left).length + (d.stacks p.right).length := by omega
    nlinarith

end SubexponentialSAT.ArithmeticCalls

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ArithmeticExpressionSupport
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

namespace SubexponentialSAT.ArithmeticExpressionSupport

open SubexponentialSAT.BitProgram SubexponentialSAT.StructuredCalls

theorem clear_eval {S : ℕ} (port : Fin S) (d : Data S) :
    Eval (clearCmd port) (2 * (d.stacks port).length + 3) d
      ⟨readRegs d.regs 0 1 none, Function.update d.stacks port []⟩ := by
  apply Eval.call
  exact ListRegisterProgram.clear_run port (0 : Fin 8) 1 d.regs d.stacks

end SubexponentialSAT.ArithmeticExpressionSupport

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

end SubexponentialSAT.StructuredCalls

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SqrtLogSpace_DisjointReuse_ParameterBank
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_stack_self _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_one _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_three _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_two _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_zero _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_equivalent _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_reverse _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_stacks _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_strict _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_found _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_payload _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_present _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_source _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_state _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_tag _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Fixed Boolean-stack arithmetic in a 19-word data bank and 13 scratch stacks. -/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram

open BitProgram StructuredCalls BinaryArithmetic

theorem state_work (r : Regs) (w : Words) (i : Fin 32) (hi : 19 ≤ i.val) :
    (state r w).stacks i = [] := by simp [state, show ¬ i.val < 19 by omega]

theorem state_update (r rf : Regs) (w : Words) (i : Fin 19) (word : List Bool) :
    (⟨rf, Function.update (state r w).stacks (port i) word⟩ : Data) =
      state rf (Function.update w i word) := by
  apply CounterForPrograms.data_ext <;> try rfl
  funext j
  by_cases hj : j.val < 19
  · simp [state, Function.update_apply, port, hj, Fin.ext_iff]
  · have hji : j ≠ port i := by
      intro he
      have he' : j.val = i.val := congrArg (fun x : Fin 32 => x.val) he
      have hi := i.isLt
      omega
    simp [state, Function.update_apply, hj, hji]

theorem work_lower_bound (m : ℕ) (hm : m ≤ 13) (i : Fin m) :
    19 ≤ (work m hm i).val := by
  rw [work_val]
  omega

theorem add_eval (r : Regs) (w : Words) (a b o : Fin 19)
    (hoa : o ≠ a) (hob : o ≠ b) (ho : w o = []) :
    ∃ t rf word,
      Eval (addCmd a b o hoa hob) t (state r w)
        (state rf (Function.update w o word)) ∧
      toNat word = toNat (w a) + toNat (w b) ∧
      word.length ≤ (w a).length + (w b).length + 1 ∧
      t ≤ 100 * ((w a).length + (w b).length + 1) ^ 2 := by
  have hv : ArithmeticCalls.Valid (arithmeticPorts a b o hoa hob) (state r w) := by
    constructor
    · simpa only [arithmeticPorts, state_port] using ho
    · intro i
      simpa only [arithmeticPorts] using
        state_work r w (work 5 (by decide) i) (work_lower_bound 5 (by decide) i)
  obtain ⟨t, rf, word, he, hval, hlen, htime⟩ :=
    ArithmeticCalls.addAt_eval (arithmeticPorts a b o hoa hob) (state r w) hv
  refine ⟨t, rf, word, ?_, ?_, ?_, ?_⟩
  · simpa only [addCmd, arithmeticPorts, state_update] using he
  · simpa only [arithmeticPorts, state_port] using hval
  · simpa only [arithmeticPorts, state_port] using hlen
  · simpa only [arithmeticPorts, state_port] using htime

theorem copy_eval (r : Regs) (w : Words) (a o : Fin 19) (hoa : o ≠ a) (ho : w o = []) :
    ∃ rf, Eval (copyCmd a o) (7*(w a).length+5) (state r w)
        (state rf (Function.update w o (w a))) := by
  have hh := ArithmeticCalls.copyAt_eval (port a) (port o) (work 1 (by decide) 0) (state r w)
    (by intro h; exact hoa ((Fin.castAdd_injective 19 13) h.symm))
    (work_ne_port 1 (by decide) 0 a).symm
    (work_ne_port 1 (by decide) 0 o)
    (by simpa using ho)
    (state_work r w (work 1 (by decide) 0) (work_lower_bound 1 (by decide) 0))
  refine ⟨readRegs r 0 1 none, ?_⟩
  simpa only [copyCmd, ArithmeticCalls.afterCopy, state_regs, state_port, state_update] using hh


theorem clear_eval (r : Regs) (w : Words) (a : Fin 19) :
    ∃ rf, Eval (clearCmd a) (2 * (w a).length + 3) (state r w)
      (state rf (Function.update w a [])) := by
  have h := ArithmeticExpressionSupport.clear_eval (port a) (state r w)
  refine ⟨readRegs r 0 1 none, ?_⟩
  simpa only [clearCmd, state_regs, state_port, state_update] using h


end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SqrtLogSpace_DisjointReuse_SparseBudgetProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_found _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_payload _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_present _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_source _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_state _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_tag _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Filter.keep_clauseCode _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
Concrete finite-control construction of the Appendix A dyadic search.
The input budget is `1 / s`; the search uses only exact binary arithmetic.
This file separates command construction from theorems about its execution.
-/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram

open BitProgram StructuredCalls BinaryArithmetic
open ParametersProgram
open scoped BigOperators

theorem Arithmetic.eval (op : Arithmetic) (r : Regs) (w : Words)
    (a b o : Fin 19) (hoa : o ≠ a) (hob : o ≠ b) (ho : w o = []) :
    ∃ t rf word, Eval (op.command a b o hoa hob) t (state r w)
        (state rf (Function.update w o word)) ∧
      toNat word = op.value (toNat (w a)) (toNat (w b)) ∧
      word.length ≤ (w a).length + (w b).length + 1 ∧
      t ≤ 100 * ((w a).length + (w b).length + 1) ^ 2 := by
  cases op with
  | add => exact add_eval r w a b o hoa hob ho
  | multiply => exact multiply_eval r w a b o hoa hob ho

theorem replace_eval_oai (op : Arithmetic) (r : Regs) (w : Words)
    (a b o tmp : Fin 19) (hta : tmp ≠ a) (htb : tmp ≠ b)
    (hto : tmp ≠ o) (ht : w tmp = []) :
    ∃ t rf word, Eval (replaceCmd op a b o tmp hta htb) t (state r w)
        (state rf (Function.update w o word)) ∧
      toNat word = op.value (toNat (w a)) (toNat (w b)) ∧
      word.length ≤ (w a).length + (w b).length + 1 ∧
      t ≤ 150 * ((w a).length + (w b).length + (w o).length + 2) ^ 2 := by
  obtain ⟨t, r₁, word, he, hv, hl, htime⟩ := op.eval r w a b tmp hta htb ht
  obtain ⟨r₂, hc⟩ := clear_eval r₁ (Function.update w tmp word) o
  obtain ⟨r₃, hp⟩ := copy_eval r₂ (Function.update (Function.update w tmp word) o [])
    tmp o hto.symm (by simp)
  obtain ⟨r₄, hz⟩ := clear_eval r₃
    (Function.update (Function.update (Function.update w tmp word) o []) o word) tmp
  have hframe : Function.update
      (Function.update (Function.update (Function.update w tmp word) o []) o word) tmp [] =
      Function.update w o word := by
    funext i
    by_cases hi : i = tmp
    · subst i
      simp [hto, ht]
    · by_cases hio : i = o
      · subst i
        simp [Ne.symm hto]
      · simp [hi, hio]
  refine ⟨t + (2 * (w o).length + 3 +
      (7 * word.length + 5 + (2 * word.length + 3))), r₄, word, ?_, hv, hl, ?_⟩
  · have hp' := hp
    simp only [Function.update_of_ne hto, Function.update_self] at hp'
    have hc' := hc
    simp only [Function.update_of_ne hto.symm] at hc'
    have hz' := hz
    simp only [Function.update_of_ne hto, Function.update_self] at hz'
    simpa only [replaceCmd, hframe] using he.seq (hc'.seq (hp'.seq hz'))
  · nlinarith

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram
end

theorem solution : type_of% @OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.replace_eval_oai := @OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.replace_eval_oai
