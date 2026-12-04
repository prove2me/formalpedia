-- Prove2me | solution 1 for OAI.Computability.NearSquareRoot.GeneratorInputRun.Programs.uniformMultiplicationSpec_q684
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-04T05:02:14.730707+00:00
-- url     : https://prove2.me/submissions/ace5856f-b46b-45a9-b5ae-e16c5562de3c

import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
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
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.TuringMachine.Config
import Mathlib.Computability.TuringMachine.StackTuringMachine
import Mathlib.Computability.TuringMachine.ToPartrec
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Defs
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
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_9f.hex_87.Def_OAIIntMulTapeModel
import Definitions.hex_b1.hex_59.Def_OAIIntMulTapes
import Definitions.hex_63.hex_0a.Def_OAIQ684E000
import Definitions.hex_cb.hex_9c.Def_OAIQ684E001
import Definitions.hex_20.hex_8c.Def_OAIQ684N016
import Theorems.hex_94.hex_17.Thm_OAI_Computability_NearSquareRoot_Uniform_IndexedSlot_slots_q684

section
-- module Solutions.OAIQ684N.NearSquareRoot_Asymptotic
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The exponent in the uniform multiplication bound

Here `T n` is a single worst-case step count. Constants and length thresholds
may depend on the accuracy requested for the exponent.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

open Filter
open scoped Topology

theorem tendsto_logScale : Tendsto logScale atTop atTop :=
  tendsto_atTop_add_const_left _ _ (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- Candidate index `j` gives excess exponent `1/(j+2)` for the same step count. -/
theorem allEpsilonBounds_of_indexed {T : ℕ → ℕ}
    (h : ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      (T n : ℝ) ≤ C * n * logScale n ^ ((1 : ℝ) / 2 + 1 / (j + 2 : ℝ))) :
    AllEpsilonBounds T := by
  intro ε hε
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  obtain ⟨C, hpos, hC⟩ := h j
  refine ⟨C, hpos, ?_⟩
  have hsmall : 1 / (j + 2 : ℝ) ≤ 1 / (j + 1 : ℝ) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  filter_upwards [hC, tendsto_logScale.eventually_ge_atTop 1] with n hn hb
  exact hn.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hb (by linarith)) (by positivity))

/-- At a fixed nonnegative exponent, one larger constant covers every positive
width. The original natural clock is kept for the finitely many short inputs. -/
theorem fixedExponentBound_forall_pos {T : ℕ → ℕ} {γ C : ℝ} (hγ : 0 ≤ γ) (hC : 0 < C)
    (hT : ∀ᶠ n in atTop, (T n : ℝ) ≤ C * n * logScale n ^ γ) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 0 < n → (T n : ℝ) ≤ K * n * logScale n ^ γ := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hT
  let M : ℕ := ∑ i ∈ Finset.range N, T i
  refine ⟨max C M, hC.trans_le (le_max_left ..), ?_⟩
  intro n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hb : 1 ≤ logScale n := by
    unfold logScale
    linarith [Real.log_nonneg hn']
  have hpow : 1 ≤ logScale n ^ γ :=
    Real.one_le_rpow hb hγ
  by_cases hl : N ≤ n
  · exact (hN n hl).trans (by gcongr; exact le_max_left ..)
  · have hm : T n ≤ M := Finset.single_le_sum (f := T)
        (fun i _ => Nat.zero_le (T i)) (Finset.mem_range.mpr (by omega : n < N))
    have hbound : (T n : ℝ) ≤ max C (M : ℝ) :=
      (show (T n : ℝ) ≤ M by exact_mod_cast hm).trans (le_max_right ..)
    calc
      (T n : ℝ) ≤ max C (M : ℝ) := hbound
      _ = max C (M : ℝ) * 1 * 1 := by ring
      _ ≤ max C (M : ℝ) * n * logScale n ^ γ := by gcongr

/-- For natural step counts, the constant can cover every positive input length. -/
theorem allEpsilonBounds_iff_forall_pos (T : ℕ → ℕ) :
    AllEpsilonBounds T ↔ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, 0 < n → (T n : ℝ) ≤ C * n * logScale n ^ ((1 : ℝ) / 2 + ε) := by
  constructor
  · intro h ε hε
    obtain ⟨C, hC, hT⟩ := h ε hε
    exact fixedExponentBound_forall_pos (by linarith) hC hT
  · intro h ε hε
    obtain ⟨C, hC, hT⟩ := h ε hε
    exact ⟨C, hC, (eventually_gt_atTop 0).mono hT⟩

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleUniversal
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.CommonAlphabet.Align.side_step _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.fetch_at_split _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A single finite interpreter for programs with arbitrary finite control

The interpreted alphabet and number of data heads are common to all programs.
Two extra tapes contain identical transition lists. One head locates a row,
while the other is parked at the origin. A selected branch contains its output
moves and a unary destination row number. Reading these ticks scans the other
copy up to its destination; rewinding the used copy exchanges the two roles.
The transition function itself is independent of the table and state count.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Universal

open IntegerMultiplication
variable {A I : Type}



private theorem rom_move (s : ℤ → Tag A I) (p : ℤ) (m : TM.Move) :
    (atCell s p).apply ((atCell s p).view 0, m) = atCell s (p + m.shift) := by
  simp only [atCell, TM.Tape.apply, add_zero, TM.Tape.mk.injEq, true_and]
  funext d
  split <;> rename_i h
  · rw [show p + m.shift + d = p by omega]
  · rw [show p + m.shift + d = p + (d + m.shift) by omega]

private theorem data_write (t : TM.Tape A) (a : A) (m : TM.Move) :
    (dataCell (I := I) t).apply (.inl a, m) = dataCell (t.apply (a,m)) := by
  simp only [dataCell, TM.Tape.apply, TM.Tape.mk.injEq, true_and]
  funext d
  split <;> rfl

private theorem data_stay (t : TM.Tape A) :
    (dataCell (I := I) t).apply ((dataCell t).view 0, .stay) = dataCell t := by
  simp only [dataCell, TM.Tape.apply, TM.Move.shift, add_zero, TM.Tape.mk.injEq, true_and]
  funext d
  split <;> simp_all

private theorem advance_issue {m : TM.Rule (Letter A I) PC (Index I)}
    (s : ℤ → Tag A I) (d : I → TM.Tape A) (b : Bool) (f f' : Phase) (p q : ℤ)
    (mp mq : TM.Move) (op : Option (I → A × TM.Move))
    (h : m (b,f) (heads (conf s d b f p q)) =
      issue (heads (conf s d b f p q)) b (b,f') mp mq op) :
    TM.advance m (conf s d b f p q) =
      some (conf s (updated d op) b f' (p+mp.shift) (q+mq.shift)) := by
  unfold TM.advance
  change Option.map _ (m (b,f) (heads _)) = _
  rw [h]
  simp only [issue, Option.map_some, Option.some.injEq]
  apply congrArg (TM.Config.mk (b,f'))
  funext i
  cases i with
  | inl i =>
    cases op with
    | none => exact data_stay (d i)
    | some o => exact data_write (d i) (o i).1 (o i).2
  | inr j =>
    by_cases he : j = b
    · subst j; simpa [heads, conf] using rom_move s p mp
    · simpa [heads, conf, he] using rom_move s q mq

section
variable [Finite A] [Finite I] (blank : A) (s : ℤ → Tag A I) (d : I → TM.Tape A)
    (b : Bool) (p q : ℤ)

theorem seek_next (h : ¬ branchReads (fun i => (d i).view 0) (s p)) :
    TM.advance (rule blank) (conf s d b .seek p q) =
      some (conf s d b .seek (p+1) q) := by
  have := advance_issue (m := rule blank) s d b .seek .seek p q .right .stay none (by
    simp only [rule, tag_conf, ite_true, if_true, read_conf]
    cases he : s p <;> simp_all [branchReads])
  simpa [updated, TM.Move.shift] using this

theorem seek_apply {op : I → A × TM.Move}
    (h : s p = .branch (fun i => (d i).view 0) (some op)) :
    TM.advance (rule blank) (conf s d b .seek p q) =
      some (conf s (fun i => (d i).apply (op i)) b .dest (p+1) (q+1)) := by
  exact advance_issue (m := rule blank) s d b .seek .dest p q .right .right (some op) (by
    simp [rule, h])

theorem seek_halt (h : s p = .branch (fun i => (d i).view 0) none) :
    TM.advance (rule blank) (conf s d b .seek p q) = none := by
  unfold TM.advance
  change Option.map _ (rule blank (b,.seek) (heads _)) = _
  simp [rule, h]

theorem dest_tick (h : s p = .tick) :
    TM.advance (rule blank) (conf s d b .dest p q) =
      some (conf s d b .skip p (q+1)) := by
  have := advance_issue (m := rule blank) s d b .dest .skip p q .stay .right none (by
    simp [rule, h])
  simpa [updated, TM.Move.shift] using this

theorem dest_end (h : s p ≠ .tick) :
    TM.advance (rule blank) (conf s d b .dest p q) =
      some (conf s d b .rewind p q) := by
  have := advance_issue (m := rule blank) s d b .dest .rewind p q .stay .stay none (by
    simp only [rule, tag_conf, ite_true, if_true])
  simpa [updated, TM.Move.shift] using this

theorem skip_next (h : s q ≠ .row) :
    TM.advance (rule blank) (conf s d b .skip p q) =
      some (conf s d b .skip p (q+1)) := by
  have := advance_issue (m := rule blank) s d b .skip .skip p q .stay .right none (by
    simp only [rule, tag_conf, Bool.not_eq_self, ite_false, if_false])
  simpa [updated, TM.Move.shift] using this

theorem skip_row (h : s q = .row) :
    TM.advance (rule blank) (conf s d b .skip p q) =
      some (conf s d b .dest (p+1) q) := by
  have := advance_issue (m := rule blank) s d b .skip .dest p q .right .stay none (by
    simp [rule, h])
  simpa [updated, TM.Move.shift] using this

theorem rewind_left (h : s p ≠ .origin) :
    TM.advance (rule blank) (conf s d b .rewind p q) =
      some (conf s d b .rewind (p-1) q) := by
  have := advance_issue (m := rule blank) s d b .rewind .rewind p q .left .stay none (by
    simp only [rule, tag_conf, ite_true, if_true])
  simpa [updated, TM.Move.shift, sub_eq_add_neg] using this

theorem rewind_swap (h : s p = .origin) :
    TM.advance (rule blank) (conf s d b .rewind p q) =
      some (conf s d (!b) .seek q p) := by
  unfold TM.advance
  change Option.map _ (rule blank (b,.rewind) (heads _)) = _
  simp only [rule, tag_conf, ite_true, if_true, h, issue, Option.map_some, Option.some.injEq]
  apply congrArg (TM.Config.mk (A := Letter A I) (I := Index I) ((!b,.seek) : PC))
  funext i
  cases i with
  | inl i => exact data_stay (d i)
  | inr j =>
    cases b <;> cases j <;> simpa [heads, conf, TM.Move.shift] using rom_move s _ .stay

end
end Universal

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# ROM encoding for the fixed interpreter

Each finite-control candidate contributes one row per control state. A row stores
a literal branch per possible read tuple, followed by the unary destination for a
moving transition. The list of read tuples is supplied explicitly, so the encoder
computes from an effectively enumerated alphabet and fixed tape set.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Universal

open IntegerMultiplication
variable {A I : Type} {m : ℕ}

theorem program_row (machine : TM.Rule A (Fin m) I) (reads : List (I → A)) (q : Fin m) :
    program machine reads =
      .origin :: (beforeRows machine reads q ++ rowCode machine reads q ++ afterRow machine reads q) := by
  have hi : q.val < (List.finRange m).length := by simp
  have h := List.take_append_drop q.val (List.finRange m)
  rw [List.drop_eq_getElem_cons hi] at h
  have e : (List.finRange m)[q.val] = q := Fin.ext (by simp)
  rw [e] at h
  unfold program beforeRows afterRow
  conv_lhs => rw [← h]
  simp [List.flatMap_append, List.append_assoc]

private theorem entry_classify (machine : TM.Rule A (Fin m) I) (q : Fin m)
    (r : I → A) {x : Tag A I} (hx : x ∈ entryCode machine q r) :
    x = .branch r (commands (machine q r)) ∨ x = .tick := by
  simpa [entryCode, List.mem_replicate] using
    (List.mem_cons.mp hx).imp_right (fun h => (List.mem_replicate.mp h).2)

private theorem row_classify (machine : TM.Rule A (Fin m) I) (rs : List (I → A)) (q : Fin m)
    {x : Tag A I} (h : x ∈ rowCode machine rs q) :
    x = .row ∨ (∃ r op, x = .branch r op) ∨ x = .tick := by
  rcases List.mem_cons.mp h with eq | more
  · exact .inl eq
  obtain ⟨r,_,hx⟩ := List.mem_flatMap.mp more
  rcases entry_classify machine q r hx with e | e
  · exact .inr (.inl ⟨_, _, e⟩)
  · exact .inr (.inr e)

/-- Rewind sees an origin marker only at program cell zero. -/
theorem program_no_other_origin (machine : TM.Rule A (Fin m) I) (rs : List (I → A)) :
    Tag.origin ∉ (program machine rs).tail := by
  unfold program
  simp only [List.tail_cons, List.mem_append, List.mem_singleton, reduceCtorEq, or_false]
  intro h
  obtain ⟨q,_,hq⟩ := List.mem_flatMap.mp h
  rcases row_classify machine rs q hq with e | ⟨_,_,e⟩ | e <;> cases e

private theorem first_occurrence {β : Type*} {b : β} {bs : List β} (hb : b ∈ bs) :
    ∃ pre post, bs = pre ++ b :: post ∧ b ∉ pre := by
  classical
  induction bs with
  | nil => simp at hb
  | cons a bs ih =>
    by_cases h : b = a
    · exact ⟨[],bs,by simp [h],by simp⟩
    obtain ⟨pre,post,eq,absent⟩ := ih ((List.mem_cons.mp hb).resolve_left h)
    exact ⟨a :: pre,post,by simp [eq],by simp [h,absent]⟩

private theorem post_non_tick (machine : TM.Rule A (Fin m) I) (rs post : List (I → A))
    (q : Fin m) :
    ∃ tag rest, post.flatMap (entryCode machine q) ++ afterRow machine rs q = tag :: rest ∧
      tag ≠ .tick := by
  cases post with
  | cons r l => exact ⟨_,_,rfl,by intro h; cases h⟩
  | nil =>
    unfold afterRow
    cases h : (List.finRange m).drop (q.val + 1) with
    | nil => exact ⟨_,_,rfl,by intro h; cases h⟩
    | cons l ls => exact ⟨_,_,rfl,by intro h; cases h⟩

/-- Scanning from the row marker finds the selected physical instruction. Its unary
destination is self-delimited even for the final branch of the final row. -/
theorem program_branch (machine : TM.Rule A (Fin m) I) (rs : List (I → A))
    (q : Fin m) (read : I → A) (hr : read ∈ rs) :
    ∃ skipped next rest,
      program machine rs = .origin :: (beforeRows machine rs q ++ .row ::
        (skipped ++ .branch read (commands (machine q read)) ::
          (List.replicate (target (machine q read)) .tick ++ next :: rest))) ∧
      (∀ x ∈ skipped, ¬ isBranchOf read x ∧ x ≠ .row ∧ x ≠ .origin ∧ x ≠ .endCode) ∧
      next ≠ .tick := by
  obtain ⟨pre,post,split,absent⟩ := first_occurrence hr
  obtain ⟨next,rest,tailEq,ne⟩ := post_non_tick machine rs post q
  refine ⟨pre.flatMap (entryCode machine q), next, rest, ?_, ?_, ne⟩
  · rw [program_row machine rs q]
    simp only [rowCode]
    rw [show rs.flatMap (entryCode machine q) =
        pre.flatMap (entryCode machine q) ++ entryCode machine q read ++
        post.flatMap (entryCode machine q) by simp [split,List.append_assoc]]
    simp only [entryCode, List.append_assoc, List.cons_append, tailEq]
  · intro x hx
    obtain ⟨r,hr',hx⟩ := List.mem_flatMap.mp hx
    have ne : r ≠ read := fun eq => absent (eq ▸ hr')
    rcases entry_classify machine q r hx with rfl | rfl <;> simp [isBranchOf,ne]

theorem fetch_row (machine : TM.Rule A (Fin m) I) (rs : List (I → A)) (q : Fin m) :
    fetch (program machine rs) (rowAddress machine rs q) = .row := by
  rw [program_row machine rs q]
  simpa [rowAddress,rowCode,List.append_assoc] using
    (fetch_at_split (.origin :: beforeRows machine rs q)
      (rs.flatMap (entryCode machine q) ++ afterRow machine rs q) (.row : Tag A I))

/-- Read a cell inside a known consecutive segment of the ROM. -/
theorem fetch_inside (pre xs post : List (Tag A I)) (k : ℕ) (hk : k < xs.length) :
    fetch (pre ++ (xs ++ post)) (pre.length + k : ℕ) = xs[k] := by
  change ((pre ++ (xs ++ post))[pre.length+k]?).getD .endCode = xs[k]
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left hk, List.getElem?_eq_getElem hk]
  rfl

theorem fetch_origin (machine : TM.Rule A (Fin m) I) (rs : List (I → A)) :
    fetch (program machine rs) 0 = .origin := rfl

theorem fetch_no_origin (machine : TM.Rule A (Fin m) I) (rs : List (I → A)) (x : ℕ)
    (hx : 0 < x) : fetch (program machine rs) x ≠ .origin := by
  cases x with
  | zero => omega
  | succ x =>
    intro e
    change ((program machine rs).tail[x]?).getD .endCode = .origin at e
    cases hg : (program machine rs).tail[x]? with
    | none => simp [hg] at e
    | some c =>
      simp only [hg, Option.getD_some] at e
      subst c
      exact program_no_other_origin machine rs (List.mem_of_getElem? hg)

theorem rowAddress_le (machine : TM.Rule A (Fin m) I) (rs : List (I → A)) (q : Fin m) :
    rowAddress machine rs q ≤ (program machine rs).length := by
  rw [program_row machine rs q]
  simp [rowAddress]

/-- Exactly the branch tags and their unary payloads separate neighbouring row markers. -/
theorem rowAddress_next (machine : TM.Rule A (Fin m) I) (rs : List (I → A)) (q : Fin m)
    (hq : q.val + 1 < m) :
    rowAddress machine rs q < rowAddress machine rs ⟨q.val+1,hq⟩ ∧
      ∀ x : ℕ, rowAddress machine rs q < x → x < rowAddress machine rs ⟨q.val+1,hq⟩ →
        fetch (program machine rs) x ≠ .row := by
  let pre := Tag.origin :: beforeRows machine rs q
  let entries := rs.flatMap (entryCode machine q)
  have lo : pre.length = rowAddress machine rs q := rfl
  have hi : rowAddress machine rs ⟨q.val+1,hq⟩ = pre.length + 1 + entries.length := by
    have hlt : q.val < (List.finRange m).length := by simp
    have hget : (List.finRange m)[q.val] = q := Fin.ext (by simp)
    simp [rowAddress,beforeRows,List.take_succ_eq_append_getElem hlt,hget,
      pre,entries,rowCode,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  rw [hi,← lo]
  refine ⟨by omega, ?_⟩
  intro x hl hr
  let k := x - (pre.length + 1)
  have hk : k < entries.length := by dsimp [k]; omega
  have atx := fetch_inside (pre ++ [.row]) entries (afterRow machine rs q) k hk
  have eq : program machine rs = (pre ++ [.row]) ++ (entries ++ afterRow machine rs q) := by
    simp [program_row machine rs q,pre,entries,rowCode,List.append_assoc]
  rw [eq, show x = (pre ++ [Tag.row]).length + k by simp [k]; omega, atx]
  obtain ⟨r,_,h⟩ := List.mem_flatMap.mp (show entries[k] ∈ rs.flatMap _ from List.getElem_mem hk)
  rcases entry_classify machine q r h with e | e <;> simp [e]

theorem fetch_branch (machine : TM.Rule A (Fin m) I) (rs : List (I → A))
    (q : Fin m) (read : I → A) (hr : read ∈ rs) :
    ∃ off : ℕ, let w := rowAddress machine rs q + off
      (∀ k < off, ¬ branchReads read (fetch (program machine rs) (rowAddress machine rs q + k : ℕ))) ∧
      fetch (program machine rs) w = .branch read (commands (machine q read)) ∧
      (∀ k < target (machine q read), fetch (program machine rs) (w+1+k : ℕ) = .tick) ∧
      fetch (program machine rs) (w+1+target (machine q read) : ℕ) ≠ .tick ∧
      w+1+target (machine q read) ≤ (program machine rs).length := by
  obtain ⟨skipped,next,rest,eq,skip,ne⟩ := program_branch machine rs q read hr
  let pre := Tag.origin :: beforeRows machine rs q
  let seen := Tag.row :: skipped
  let instr := Tag.branch read (commands (machine q read))
  let ticks := List.replicate (target (machine q read)) (Tag.tick : Tag A I)
  have eq' : program machine rs = pre ++ (seen ++ instr :: (ticks ++ next :: rest)) := by
    simpa [pre,seen,instr,ticks,List.append_assoc] using eq
  change ∃ off : ℕ, _
  refine ⟨seen.length, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    have atx := fetch_inside pre seen (instr :: (ticks ++ next :: rest)) k hk
    rw [eq', show rowAddress machine rs q = pre.length from rfl, atx]
    have mem := List.getElem_mem hk
    rcases List.mem_cons.mp (show seen[k] ∈ Tag.row :: skipped from mem) with e | h
    · simp [e,branchReads]
    · intro hmatch
      apply (skip _ h).1
      cases e : seen[k] with
      | branch r op =>
        rw [e] at hmatch
        exact ⟨op, by rw [show r = read from hmatch]⟩
      | _ => rw [e] at hmatch; contradiction
  · rw [show rowAddress machine rs q = pre.length from rfl]
    change fetch (program machine rs) (pre.length + seen.length : ℕ) = instr
    simpa only [eq',← List.append_assoc,List.length_append] using
      (fetch_at_split (pre ++ seen) (ticks ++ next :: rest) instr)
  · intro k hk
    have hkt : k < ticks.length := by simpa [ticks] using hk
    let p := pre ++ seen ++ [instr]
    have hcode : program machine rs = p ++ (ticks ++ next :: rest) := by
      simp [eq',p,List.append_assoc]
    have hlen : rowAddress machine rs q + seen.length + 1 = p.length := by
      simp [p,pre,rowAddress]
      omega
    rw [hcode,hlen,fetch_inside p ticks _ k hkt]
    simp [ticks]
  · let p := pre ++ seen ++ [instr] ++ ticks
    have hcode : program machine rs = p ++ next :: rest := by simp [eq',p,List.append_assoc]
    have hlen : rowAddress machine rs q + seen.length + 1 + target (machine q read) = p.length := by
      simp [p,pre,rowAddress,ticks]
      omega
    rwa [hcode,hlen,fetch_at_split]
  · rw [eq']
    simp [rowAddress,pre,seen,ticks]
    omega

end Universal

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleProgramLoad
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.CommonAlphabet.Align.side_step _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Physical storage for the interpreter's ROM

All tapes use the same blank. On a program tape a data-side blank decodes as an
end-code marker. Normalization preserves the entire transition sequence, the physical
head positions, and the contents of every data tape.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Universal

open IntegerMultiplication
variable {A I : Type}

theorem normalize_data (c : TM.Config (Letter A I) PC (Index I)) (i : I) :
    (normalize c).tape (.inl i) = c.tape (.inl i) := by
  cases h : c.tape (.inl i)
  simp [normalize,normalizeTape,normalizeLetter,h]

theorem normalize_loaded (blank : A) (code : List (Tag A I)) (d : I → TM.Tape A)
    (b : Bool) (ph : Phase) (p q : ℤ) :
    normalize (loadedConf blank code d b ph p q) = conf (fetch code) d b ph p q := by
  simp only [normalize, loadedConf, conf, TM.Config.mk.injEq, true_and]
  funext i
  cases i with
  | inl j => rfl
  | inr j =>
    change normalizeTape (.inr j) (romWord blank code (if j = b then p else q)) =
      atCell (fetch code) (if j = b then p else q)
    generalize (if j = b then p else q) = v
    unfold normalizeTape atCell romWord
    congr 1
    funext k
    change normalizeLetter (.inr j) ((TM.Tape.loaded (.inl blank) (code.map Sum.inr)).view (v+k)) = .inr (fetch code (v+k))
    cases z : v+k with
    | negSucc n => rfl
    | ofNat n =>
      simp only [TM.Tape.loaded, List.getElem?_map, fetch]
      cases code[n]? <;> rfl

private theorem norm_read (blank : A) (v : Index I → Letter A I) :
    readData blank (normHeads v) = readData blank v := rfl

private theorem norm_tag (v : Index I → Letter A I) (b : Bool) :
    tagAt (normHeads v) b = tagAt v b := by
  unfold tagAt normHeads
  cases v (.inr b) <;> rfl

private theorem norm_issue (v : Index I → Letter A I) (b : Bool) (q : PC)
    (x y : TM.Move) (o : Option (I → A × TM.Move)) :
    issue (normHeads v) b q x y o = (issue v b q x y o).map normCommand := by
  unfold issue normCommand
  congr 3
  funext i
  cases i with
  | inl i => cases o <;> rfl
  | inr j => rfl

private theorem norm_rule [Finite A] [Finite I] (blank : A) (q : PC)
    (v : Index I → Letter A I) :
    rule blank q (normHeads v) = (rule blank q v).map normCommand := by
  classical
  obtain ⟨b,q⟩ := q
  cases q with
  | seek =>
    simp only [rule,norm_tag,norm_read]
    cases tagAt v b with
    | branch r op => by_cases h : r = readData blank v <;> cases op <;> simp [h,norm_issue]
    | _ => apply norm_issue
  | skip =>
    simp only [rule,norm_tag]
    cases tagAt v (!b) <;> apply norm_issue
  | dest | rewind =>
    simp only [rule,norm_tag]
    cases tagAt v b <;> apply norm_issue

private theorem norm_apply (i : Index I) (t : TM.Tape (Letter A I)) (cmd : Letter A I × TM.Move) :
    (normalizeTape i t).apply (normalizeLetter i cmd.1,cmd.2) =
      normalizeTape i (t.apply cmd) := by
  simp only [normalizeTape,TM.Tape.apply,TM.Tape.mk.injEq,true_and]
  funext d
  split <;> simp_all

/-- Every transition commutes with decoding physically blank ROM cells. -/
theorem normalize_advance [Finite A] [Finite I] (blank : A)
    (c : TM.Config (Letter A I) PC (Index I)) :
    TM.advance (rule blank) (normalize c) = (TM.advance (rule blank) c).map normalize := by
  let v := fun i => (c.tape i).view 0
  change (rule blank c.pc (normHeads v)).map _ = ((rule blank c.pc v).map _).map _
  rw [norm_rule]
  cases op : rule blank c.pc v with
  | none => rfl
  | some cmds =>
    simp only [Option.map_some,Option.some.injEq]
    congr 1
    funext i
    exact norm_apply i _ _

/-- Pull an ideal trace back to the real finite ROM words with the same number of steps. -/
theorem pull_trace [Finite A] [Finite I] {blank : A}
    {c y : TM.Config (Letter A I) PC (Index I)} {n : ℕ}
    (r : Trace (TM.advance (rule blank)) (normalize c) n y) :
    ∃ z, Trace (TM.advance (rule blank)) c n z ∧ normalize z = y := by
  generalize h : normalize c = x at r
  induction r generalizing c with
  | nil => exact ⟨c,.nil _,h⟩
  | @cons x u y n hu _ ih =>
    rw [← h,normalize_advance] at hu
    cases hc : TM.advance (rule blank) c with
    | none => simp [hc] at hu
    | some c' =>
      have e : normalize c' = u := by simpa [hc] using hu
      obtain ⟨z,hz,eq⟩ := ih e
      exact ⟨z,.cons hc hz,eq⟩

theorem pull_halt [Finite A] [Finite I] {blank : A} {c : TM.Config (Letter A I) PC (Index I)}
    (h : TM.advance (rule blank) (normalize c) = none) : TM.advance (rule blank) c = none := by
  simpa only [normalize_advance, Option.map_eq_none_iff] using h

/-- Normalization preserves prefix head positions, including the odd steps of any caller. -/
theorem pull_space [Finite A] [Finite I] {blank : A} {c : TM.Config (Letter A I) PC (Index I)}
    {n s : ℕ} (h : VisitsAtMost (rule blank) (normalize c) n s) :
    VisitsAtMost (rule blank) c n s := by
  obtain ⟨cells,hcard,hmem⟩ := h
  refine ⟨cells,hcard,?_⟩
  intro t ht z hz i
  have liftTrace {a b : TM.Config (Letter A I) PC (Index I)} {k : ℕ}
      (tr : Trace (TM.advance (rule blank)) a k b) :
      Trace (TM.advance (rule blank)) (normalize a) k (normalize b) := by
    induction tr with
    | nil => exact .nil _
    | cons step _ ih => exact .cons (by rw [normalize_advance,step]; rfl) ih
  exact hmem t ht (normalize z) (liftTrace hz) i

end Universal

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_VisitedCells
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Distinct physical cells visited by a deterministic multitape execution -/

namespace OAI
namespace Computability
namespace NearSquareRoot

open IntegerMultiplication

/-- Two halting traces from the same start must take the same time and have the same endpoint. -/
theorem halting_trace_unique {X : Type*} {step : X → Option X} {x y z : X}
    {n m : ℕ} (hy : Trace step x n y) (halt_y : step y = none)
    (hz : Trace step x m z) (halt_z : step z = none) : n = m ∧ y = z := by
  induction hy generalizing m z with
  | nil x =>
    cases hz with
    | nil => exact ⟨rfl, rfl⟩
    | cons h _ => rw [halt_y] at h; contradiction
  | @cons x a y n hxa _ ih =>
    cases hz with
    | nil => rw [halt_z] at hxa; contradiction
    | @cons _ b _ k hxb hb =>
      have hab : a = b := Option.some.inj (hxa.symm.trans hxb)
      subst b
      obtain ⟨rfl, rfl⟩ := ih halt_y hb halt_z
      exact ⟨rfl, rfl⟩

variable {A Q I : Type}

variable [Fintype I] {m : TM.Rule A Q I} {init : TM.Config A Q I}
  {steps : ℕ}

/-- For positive input length, symmetric fences of radius `R * n` have an absolute
space constant depending only on the fixed tape count and `R`. -/
theorem visitsAtMost_of_linear_fence (R n : ℕ) (hn : 0 < n)
    (hpos : ∀ u ≤ steps, ∀ c : TM.Config A Q I, Trace (TM.advance m) init u c →
      ∀ i : I, -((R * n : ℕ) : ℤ) ≤ (c.tape i).pos ∧ (c.tape i).pos ≤ (R * n : ℕ)) :
    VisitsAtMost m init steps ((Fintype.card I * (2 * R + 1)) * n) := by
  obtain ⟨s, hs, hc⟩ := visitsAtMost_of_common_fence _ _ hpos
  refine ⟨s, hs.trans ?_, hc⟩
  rw [Nat.mul_assoc, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  omega

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ShortWordSpace
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Prefix bounds for stack compilation

A uniform cap on the live height of a compiled stack gives one absolute
interval containing every physical head position, including the intermediate
step of the two-step compiler. Repeated visits consume no extra cells.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

open IntegerMultiplication

section
variable {A Q I : Type} {m : TM.Rule A Q I} {lo hi : I → ℤ}
  {x y z : TM.Config A Q I} {s t : ℕ}

/-- Sequential calls on the same physical tapes share all previously visited cells
inside their common fences. Their clocks add. -/
theorem FencedRun.trans (left : FencedRun m lo hi x s y)
    (right : FencedRun m lo hi y t z) : FencedRun m lo hi x (s + t) z := by
  refine ⟨left.1.trans right.1, fun u hu c hx i => ?_⟩
  by_cases h : u ≤ s
  · exact left.2 u h c hx i
  obtain ⟨mid, first, last⟩ := trace_split hx (k := s) (by omega)
  have e := trace_endpoint_unique first left.1
  subst mid
  exact right.2 (u - s) (by omega) c last i

/-- Any record call of duration at most a local clock fits in that radius around its
starting heads. A new call can reuse these same intervals after restoring its heads. -/
theorem fencedRun_of_call_clock (run : Trace (TM.advance m) x t y) (clock : ℕ)
    (budget : t ≤ clock) (start : ∀ i,
      lo i + clock ≤ (x.tape i).pos ∧ (x.tape i).pos ≤ hi i - clock) :
    FencedRun m lo hi x t y := by
  refine ⟨run, fun u hu c hx i => ?_⟩
  obtain ⟨a, b⟩ := head_excursion hx i
  obtain ⟨c, d⟩ := start i
  omega

theorem FencedRun.visitsAtMost [Fintype I] (run : FencedRun m lo hi x t z) :
    VisitsAtMost m x t (∑ i, (hi i + 1 - lo i).toNat) :=
  visitsAtMost_of_tape_fences lo hi run.2

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetROMCellsTrace
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Data-head invariants of physical ROM scans -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Universal

open IntegerMultiplication

namespace During
variable {X : Type} {s : X → Option X} {P R : X → Prop} {x y z : X} {m n : ℕ}

theorem nil (x : X) (h : P x) : During s P x 0 x :=
  ⟨.nil _,fun k hk y tr => by
    obtain rfl : k = 0 := by omega
    simpa only [trace_endpoint_unique tr (.nil x)] using h⟩

theorem trans (a : During s P x m y) (b : During s P y n z) : During s P x (m+n) z := by
  refine ⟨a.trace.trans b.trace, fun k hk u hu => ?_⟩
  by_cases h : k ≤ m
  · exact a.throughout k h u hu
  obtain ⟨v,hv,tail⟩ := trace_split hu (k := m) (by omega)
  obtain rfl := trace_endpoint_unique hv a.trace
  exact b.throughout _ (by omega) _ tail

theorem single (transition : s x = some y) (hx : P x) (hy : P y) : During s P x 1 y := by
  refine ⟨.single transition, fun k hk z hz => ?_⟩
  rcases (show k=0 ∨ k=1 by omega) with rfl | rfl
  · exact trace_endpoint_unique hz (.nil x) ▸ hx
  · exact trace_endpoint_unique hz (.single transition) ▸ hy

theorem cons (transition : s x = some y) (hx : P x) (b : During s P y n z) :
    During s P x (1+n) z :=
  (single transition hx (b.throughout _ (Nat.zero_le _) _ (.nil _))).trans b

theorem imp (h : During s P x n y) (g : ∀ v, P v → R v) : During s R x n y :=
  ⟨h.trace, fun k hk v sub => g v (h.throughout k hk v sub)⟩

end During

theorem bank_conf {A I : Type} (s : ℤ → Tag A I) (d : I → TM.Tape A) (b : Bool)
    (f : Phase) (p q : ℤ) : HasBank d (conf s d b f p q) := fun _ => rfl

end Universal

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleUniversalTrace
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.fetch_at_split _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Charged transition traces of the two-copy program reader

All lengths below count physical transitions of the fixed interpreter rule. During a row
jump one ROM head reads a stream of unary ticks and the other scans forward on the table;
the number of scanned cells is charged even on a jump across many rows.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Universal

open IntegerMultiplication
variable {A I : Type} [Finite A] [Finite I]
variable (blank : A) (s : ℤ → Tag A I) (d : I → TM.Tape A) (b : Bool)

theorem seek_steps_bank (p q l : ℕ)
    (h : ∀ k < l, ¬ branchReads (fun i => (d i).view 0) (s (p+k : ℕ))) :
    During (TM.advance (rule blank)) (HasBank d) (conf s d b .seek p q) l (conf s d b .seek (p+l : ℕ) q) := by
  induction l with
  | zero => simpa using During.nil (s := TM.advance (rule blank)) (conf s d b .seek p q) (fun _ => rfl)
  | succ l ih =>
    refine During.trans (ih (fun k hk => h k (by omega))) (During.single ?_ (fun _ => rfl) (fun _ => rfl))
    simpa [add_assoc] using seek_next blank s d b (p+l : ℕ) q (h l (by omega))

theorem skip_steps_bank (p q l : ℕ)
    (h : ∀ k < l, s (q+k : ℕ) ≠ .row) :
    During (TM.advance (rule blank)) (HasBank d) (conf s d b .skip p q) l (conf s d b .skip p (q+l : ℕ)) := by
  induction l with
  | zero => simpa using During.nil (s := TM.advance (rule blank)) (conf s d b .skip p q) (fun _ => rfl)
  | succ l ih =>
    refine During.trans (ih (fun k hk => h k (by omega))) (During.single ?_ (fun _ => rfl) (fun _ => rfl))
    simpa [add_assoc] using skip_next blank s d b p (q+l : ℕ) (h l (by omega))

theorem rewind_steps_bank (p q : ℕ) (h : ∀ k : ℕ, 0 < k → k ≤ p → s k ≠ .origin) :
    During (TM.advance (rule blank)) (HasBank d) (conf s d b .rewind p q) p (conf s d b .rewind 0 q) := by
  induction p with
  | zero => exact .nil _ (fun _ => rfl)
  | succ p ih =>
    rw [Nat.add_comm p 1]
    apply During.cons (y := conf s d b .rewind p q) _ (fun _ => rfl) (ih (fun k hk hle => h k hk (by omega)))
    simpa [Nat.add_comm] using rewind_left blank s d b (p+1 : ℕ) q (h _ (by omega) le_rfl)

/-- One unary tick selects the next row. The physical scan costs one step
per ROM cell plus one step for acknowledging the next row marker. -/
theorem jump_one_bank (p q u : ℕ) (hq : q < u) (ht : s p = .tick) (hu : s u = .row)
    (hgap : ∀ v : ℕ, q < v → v < u → s v ≠ .row) :
    During (TM.advance (rule blank)) (HasBank d) (conf s d b .dest p q) (u-q+1)
      (conf s d b .dest (p+1 : ℕ) u) := by
  let gap := u - (q+1)
  have hend : (q+1)+gap = u := by dsimp [gap]; omega
  have hg := skip_steps_bank blank s d b p (q+1) gap (fun k hk => hgap (q+1+k) (by omega) (by omega))
  rw [hend] at hg
  have h₁ : TM.advance (rule blank) (conf s d b .dest p q) =
      some (conf s d b .skip p (q+1 : ℕ)) := by simpa using dest_tick blank s d b p q ht
  have h₂ : TM.advance (rule blank) (conf s d b .skip p u) =
      some (conf s d b .dest (p+1 : ℕ) u) := by simpa using skip_row blank s d b p u hu
  convert (During.cons h₁ (fun _ => rfl) (During.trans hg (During.single h₂ (fun _ => rfl) (fun _ => rfl)))) using 1
  all_goals try with_reducible_and_instances rfl
  omega

/-- Successive unary ticks move the parked head from row zero to row `k`,
with a total time linear in the physical row address plus the unary length. -/
theorem jump_steps_bank (row : ℕ → ℕ) (p k : ℕ) (h₀ : row 0 = 1)
    (hinc : ∀ i < k, row i < row (i+1))
    (hr : ∀ i < k, s (row (i+1)) = .row)
    (hgap : ∀ i < k, ∀ v : ℕ, row i < v → v < row (i+1) → s v ≠ .row)
    (ht : ∀ i < k, s (p+i : ℕ) = .tick) :
    During (TM.advance (rule blank)) (HasBank d) (conf s d b .dest p 1)
      ((row k - 1) + k) (conf s d b .dest (p+k : ℕ) (row k)) := by
  induction k with
  | zero => simpa [h₀] using During.nil (s := TM.advance (rule blank)) (conf s d b .dest p 1) (fun _ => rfl : HasBank d _)
  | succ k ih =>
    have h₁ := ih (fun i hi => hinc i (by omega)) (fun i hi => hr i (by omega))
      (fun i hi => hgap i (by omega)) (fun i hi => ht i (by omega))
    have h₂ := jump_one_bank blank s d b (p+k) (row k) (row (k+1)) (hinc k (by omega))
      (ht k (by omega)) (hr k (by omega)) (hgap k (by omega))
    have hpos : 0 < row k := by
      cases k with
      | zero => omega
      | succ j => have := hinc j (by omega); omega
    have hlt := hinc k (by omega)
    convert During.trans h₁ h₂ using 1
    all_goals try with_reducible_and_instances rfl
    omega

end Universal

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleUniversalRun
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Simulation on the common tape family

The transition function `rule blank`, its state set and its two extra heads are
the same for every encoded finite control. The length of the finite ROM bounds
the number of physical transitions per candidate step, including the row search,
destination scan, and rewind.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Universal
open IntegerMultiplication
variable {A I : Type} [Finite A] [Finite I] {m : ℕ}
variable (blank : A) (machine : TM.Rule A (Fin m) I) (rs : List (I → A))
variable (complete : ∀ r, r ∈ rs)

include complete

/-- Before the selected branch, all data tapes still equal the old bank. From the
branch transition through the ROM rewind they equal the new bank. -/
theorem interpret_step_banks {c c' : TM.Config A (Fin m) I}
    (hm : TM.advance machine c = some c') (b : Bool) :
    ∃ t ≤ 4 * ((program machine rs).length + 1),
      During (TM.advance (rule blank)) (fun v => HasBank c.tape v ∨ HasBank c'.tape v)
        (ready machine rs b c) t (ready machine rs (!b) c') := by
  let read : I → A := fun i => (c.tape i).view 0
  cases hop : machine c.pc read with
  | none =>
    change (machine c.pc read).map _ = some c' at hm
    simp [hop] at hm
  | some pair =>
    rcases pair with ⟨z,op⟩
    change (machine c.pc read).map _ = some c' at hm
    simp only [hop, Option.map_some, Option.some.injEq] at hm
    subst c'
    let s := fetch (program machine rs)
    let d' : I → TM.Tape A := fun i => (c.tape i).apply (op i)
    obtain ⟨off,hh⟩ := fetch_branch machine rs c.pc read (complete read)
    dsimp only at hh
    rw [hop] at hh
    simp only [commands,target,Option.map_some,Option.getD_some] at hh
    rcases hh with ⟨hskip,hbranch,hticks,hend,hlen⟩
    let w := rowAddress machine rs c.pc + off
    let last := w + 1 + z.val
    let q := rowAddress machine rs z
    let row (i : ℕ) := if h : i < m then rowAddress machine rs ⟨i,h⟩ else 0
    have hz : row z.val = q := by simp [row, q]
    have h₀ : row 0 = 1 := by simp [row, Nat.zero_lt_of_lt z.isLt]
    have hsucc (i) (hi : i < z.val) := rowAddress_next machine rs
      (⟨i, hi.trans z.isLt⟩ : Fin m) (by change i+1 < m; omega)
    have hinc (i) (hi : i < z.val) : row i < row (i+1) := by
      simpa [row, hi.trans z.isLt, show i+1 < m by omega] using (hsucc i hi).1
    have hgap (i) (hi : i < z.val) : ∀ v : ℕ, row i < v → v < row (i+1) → s v ≠ .row := by
      simpa [row, hi.trans z.isLt, show i+1 < m by omega, s] using (hsucc i hi).2
    have hr (i) (hi : i < z.val) : s (row (i+1)) = .row := by
      simpa [row, show i+1 < m by omega, s] using
        fetch_row machine rs (⟨i+1, by omega⟩ : Fin m)
    have ha := seek_steps_bank blank s c.tape b (rowAddress machine rs c.pc) 0 off hskip
    have hb : TM.advance (rule blank) (conf s c.tape b .seek (w : ℤ) 0) =
        some (conf s d' b .dest (w+1 : ℕ) 1) := by
      simpa [d'] using seek_apply blank s c.tape b w 0 hbranch
    have hc := jump_steps_bank blank s d' b row (w+1) z.val h₀ hinc hr hgap hticks
    rw [hz] at hc
    have hd := dest_end blank s d' b last q hend
    have he := rewind_steps_bank blank s d' b last q (fun k hk _ => fetch_no_origin machine rs k hk)
    have hf := rewind_swap blank s d' b 0 q (fetch_origin machine rs)
    have tail := hc.trans ((During.single hd (bank_conf _ _ _ _ _ _) (bank_conf _ _ _ _ _ _)).trans
      (he.trans (During.single hf (bank_conf _ _ _ _ _ _) (bank_conf _ _ _ _ _ _))))
    have htrace := (ha.imp (fun v h => Or.inl (b := HasBank d' v) h)).trans
      (During.cons hb (Or.inl (bank_conf _ _ _ _ _ _)) (tail.imp (fun _ h => Or.inr h)))
    refine ⟨_, ?_, htrace⟩
    have hq := rowAddress_le machine rs z
    change off + (1 + ((q-1+z.val) + (1 + (last + 1)))) ≤ _
    dsimp [q,w,last] at *
    omega

theorem interpret_step {c c' : TM.Config A (Fin m) I}
    (hm : TM.advance machine c = some c') (b : Bool) :
    ∃ t ≤ 4 * ((program machine rs).length + 1),
      Trace (TM.advance (rule blank)) (ready machine rs b c) t (ready machine rs (!b) c') := by
  obtain ⟨t,ht,run⟩ := interpret_step_banks blank machine rs complete hm b
  exact ⟨t,ht,run.trace⟩

/-- At a halted state the interpreter may still scan the current row; only the
matching halt branch terminates the physical transition rule. -/
theorem interpret_halt_bank {c : TM.Config A (Fin m) I}
    (hc : TM.advance machine c = none) (b : Bool) :
    ∃ (t : ℕ) (finish : TM.Config (Letter A I) PC (Index I)),
      t ≤ (program machine rs).length ∧
      During (TM.advance (rule blank)) (HasBank c.tape) (ready machine rs b c) t finish ∧
      TM.advance (rule blank) finish = none ∧ ∀ i, finish.tape (.inl i) = dataCell (c.tape i) := by
  let read : I → A := fun i => (c.tape i).view 0
  have halt : machine c.pc read = none := by
    change (machine c.pc read).map _ = none at hc
    simpa using hc
  obtain ⟨off,hh⟩ := fetch_branch machine rs c.pc read (complete read)
  dsimp only at hh
  rw [halt] at hh
  simp only [commands,target,Option.map_none,Option.getD_none,Nat.add_zero] at hh
  rcases hh with ⟨hs,hb,_,_,hlen⟩
  let s := fetch (program machine rs)
  refine ⟨off, _, by omega, seek_steps_bank blank s c.tape b _ 0 off hs, ?_, fun _ => rfl⟩
  exact seek_halt blank s c.tape b _ 0 hb

end Universal

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleProgramLoadSpace
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Space of a finite ROM interpretation

A fixed program of length `L` takes at most `K=4(L+1)` physical transitions
between simulated boundaries. Only the selected transition moves data heads, so
the exact original data cover suffices. Both ROM heads lie between zero and `L`
at boundaries. Expanding this interval by `K` covers each ROM head throughout.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Universal
open IntegerMultiplication
variable {A I : Type} {m : ℕ}

private theorem covered_append {A Q I : Type} {m : TM.Rule A Q I}
    {x y : TM.Config A Q I} {s t : ℕ} {V : Finset (I × ℤ)}
    (r : Trace (TM.advance m) x s y) (a : covered m x s V) (b : covered m y t V) :
    covered m x (s+t) V := by
  intro k hk z hz i
  by_cases le : k ≤ s
  · exact a k le z hz i
  obtain ⟨v,hv,tail⟩ := trace_split hz (k := s) (by omega)
  obtain rfl := trace_endpoint_unique hv r
  exact b _ (by omega) _ tail i

private theorem enlarged_card (C : Finset (I × ℤ)) (L K : ℕ) :
    (enlarged C L K).card ≤ C.card + 2*(L+2*K+1) := by
  classical
  unfold enlarged
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le
    (Finset.card_image_le.trans ?_))
  simp only [Finset.card_product, Finset.card_univ, Fintype.card_bool, Int.card_Icc]
  omega

private theorem enlarged_data (C : Finset (I × ℤ)) (L K : ℕ) (i : I) (v : ℤ)
    (hv : (i,v) ∈ C) :
    ((Sum.inl i : Index I),v) ∈ enlarged C L K := by
  classical
  apply Finset.mem_union_left
  exact Finset.mem_image.mpr ⟨(i,v),hv,rfl⟩

private theorem enlarged_rom (C : Finset (I × ℤ)) (L K : ℕ) (b : Bool) (v : ℤ)
    (h : -(K : ℤ) ≤ v ∧ v ≤ (L : ℤ) + K) :
    ((Sum.inr b : Index I),v) ∈ enlarged C L K := by
  classical
  apply Finset.mem_union_right
  exact Finset.mem_image.mpr ⟨(b,v),Finset.mem_product.mpr
    ⟨Finset.mem_univ _,Finset.mem_Icc.mpr h⟩,rfl⟩

variable [Finite A] [Finite I]
variable (blank : A) (machine : TM.Rule A (Fin m) I) (rs : List (I → A))

private theorem covered_segment (c : TM.Config A (Fin m) I) (b : Bool)
    (cells : Finset (I × ℤ)) {u K : ℕ} (budget : u ≤ K)
    (bank : ∀ k ≤ u, ∀ z, Trace (TM.advance (rule blank)) (ready machine rs b c) k z →
      ∀ i : I, (i,(z.tape (.inl i)).pos) ∈ cells) :
    covered (rule blank) (ready machine rs b c) u (enlarged cells (program machine rs).length K) := by
  intro k hk z tr j
  obtain ⟨l,h⟩ := head_excursion tr j
  cases j with
  | inl i =>
    exact enlarged_data cells _ K i _ (bank k hk z tr i)
  | inr j =>
    change (if j = b then (rowAddress machine rs c.pc : ℤ) else 0) - k ≤ _ at l
    change _ ≤ (if j = b then (rowAddress machine rs c.pc : ℤ) else 0) + k at h
    have bound := rowAddress_le machine rs c.pc
    apply enlarged_rom
    by_cases e : j = b
    · subst j
      simp only [ite_true, if_true] at l h
      omega
    · simp only [ite_eq_right e] at l h
      omega

variable (complete : ∀ r, r ∈ rs)
include complete

private theorem covered_interpret {c z : TM.Config A (Fin m) I} {t : ℕ} (b : Bool)
    (tr : Trace (TM.advance machine) c t z) (halt : TM.advance machine z = none)
    {cells : Finset (I × ℤ)} (cover : covered machine c t cells) :
    let L := (program machine rs).length
    let K := 4*(L+1)
    ∃ u finish, u ≤ K*(t+1) ∧ Trace (TM.advance (rule blank)) (ready machine rs b c) u finish ∧
      TM.advance (rule blank) finish = none ∧ (∀ i, finish.tape (.inl i) = dataCell (z.tape i)) ∧
      covered (rule blank) (ready machine rs b c) u (enlarged cells L K) := by
  induction tr generalizing b with
  | nil x =>
    obtain ⟨u,finish,ht,h₁,h₂,h₃⟩ := interpret_halt_bank blank machine rs complete halt b
    have hb : u ≤ 4*((program machine rs).length + 1) := by omega
    refine ⟨u,finish,by simpa using hb,h₁.trace,h₂,h₃,
      covered_segment blank machine rs x b cells hb ?_⟩
    intro k hk v sub i
    rw [h₁.throughout k hk v sub i]
    exact cover 0 (by omega) x (.nil x) i
  | @cons x y z n step _ ih =>
    have cover' : covered machine y n cells := fun k hk a h i =>
      cover (1+k) (by omega) a (.cons step h) i
    obtain ⟨v,hv,seg⟩ := interpret_step_banks blank machine rs complete step b
    have hfront := covered_segment blank machine rs x b cells hv (fun k hk z sub i => by
      rcases seg.throughout k hk z sub with old | new
      · rw [old i]; exact cover 0 (by omega) x (.nil _) i
      · rw [new i]; exact cover' 0 (by omega) y (.nil _) i)
    obtain ⟨w,finish,hw,rest,hh,hdata,hspace⟩ := ih (!b) halt cover'
    refine ⟨v+w,finish,?_,seg.trace.trans rest,hh,hdata,covered_append seg.trace hfront hspace⟩
    dsimp only at *
    rw [show 1+n+1 = (n+1)+1 by omega,Nat.mul_add_one]
    omega

/-- Physical common-machine simulation, including the halt check, on truly
blank-padded ROM tapes. The space charge counts distinct tape/address pairs. -/
theorem interpret_loaded_halting_space_sharp {c z : TM.Config A (Fin m) I} {t S : ℕ} (b : Bool)
    (tr : Trace (TM.advance machine) c t z) (halt : TM.advance machine z = none)
    (space : VisitsAtMost machine c t S) :
    let code := program machine rs
    let K := 4*(code.length+1)
    let start := loadedConf blank code c.tape b .seek (rowAddress machine rs c.pc) 0
    ∃ u finish, u ≤ K*(t+1) ∧ Trace (TM.advance (rule blank)) start u finish ∧
      TM.advance (rule blank) finish = none ∧ (∀ i, finish.tape (.inl i) = dataCell (z.tape i)) ∧
      VisitsAtMost (rule blank) start u (S + 2*(code.length+2*K+1)) := by
  obtain ⟨cells,card,cover⟩ := space
  obtain ⟨u,f,hu,run,halted,outputs,cov⟩ := covered_interpret blank machine rs complete b tr halt cover
  unfold ready at run
  rw [← normalize_loaded blank] at run
  obtain ⟨finish,hr,hfin⟩ := pull_trace run
  refine ⟨u,finish,hu,hr,pull_halt (by rw [hfin]; exact halted),?_,pull_space ?_⟩
  · intro i
    simpa only [← hfin,normalize_data] using outputs i
  · rw [normalize_loaded]
    refine ⟨_,(enlarged_card cells _ _).trans (Nat.add_le_add_right card _),cov⟩

end Universal

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeSplitCompose
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sequential fixed-tape machines

When the first rule halts, a single transition preserves all symbols and head
positions and enters the second machine. Both phases use the same tapes.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace TapeSequence

open IntegerMultiplication

variable {A Q R I : Type}

private theorem stay_same (T : TM.Tape A) : T.apply (T.view 0, .stay) = T := by
  cases T with
  | mk p v =>
    simp only [TM.Tape.apply, TM.Move.shift, add_zero, TM.Tape.mk.injEq, true_and]
    funext i
    split_ifs with h
    · rw [h]
    · rfl

variable (m : TM.Rule A Q I) (n : TM.Rule A R I) (entry : R)

private theorem first_step {c d : TM.Config A Q I} (h : TM.advance m c = some d) :
    TM.advance (rule m n entry) (relabel Sum.inl c) = some (relabel Sum.inl d) := by
  unfold TM.advance at *
  cases e : m c.pc (fun i => (c.tape i).view 0) with
  | none => simp [e] at h
  | some action =>
    rcases action with ⟨q, op⟩
    simp only [e, Option.map_some, Option.some.injEq] at h
    subst d
    simp [relabel, rule, e]

theorem first_trace {c d : TM.Config A Q I} {t : ℕ} (h : Trace (TM.advance m) c t d) :
    Trace (TM.advance (rule m n entry)) (relabel Sum.inl c) t (relabel Sum.inl d) := by
  induction h with
  | nil => exact .nil _
  | cons hs _ ih => exact .cons (first_step m n entry hs) ih

/-- Account for the transition that passes control between phases. -/
theorem handoff {c : TM.Config A Q I} (h : TM.advance m c = none) :
    TM.advance (rule m n entry) (relabel Sum.inl c) =
      some ⟨Sum.inr entry, c.tape⟩ := by
  have e : m c.pc (fun i => (c.tape i).view 0) = none := by
    simpa [TM.advance] using h
  simp [TM.advance, rule, relabel, e, stay_same]

private theorem second_step (c : TM.Config A R I) :
    TM.advance (rule m n entry) (relabel Sum.inr c) =
      (TM.advance n c).map (relabel Sum.inr) := by
  unfold TM.advance
  cases e : n c.pc (fun i => (c.tape i).view 0) <;> simp [relabel, rule, e]

theorem second_trace {c d : TM.Config A R I} {t : ℕ} (h : Trace (TM.advance n) c t d) :
    Trace (TM.advance (rule m n entry)) (relabel Sum.inr c) t (relabel Sum.inr d) := by
  induction h with
  | nil => exact .nil _
  | cons hs _ ih => exact .cons (by rw [second_step, hs]; rfl) ih

/-- A complete run of the two machines, charging exactly one extra step.
The second starts with the absolute contents and head positions left by the first. -/
theorem run {a b : TM.Config A Q I} {c : TM.Config A R I} {s t : ℕ}
    (first : Trace (TM.advance m) a s b) (haltFirst : TM.advance m b = none)
    (second : Trace (TM.advance n) ⟨entry, b.tape⟩ t c) (haltSecond : TM.advance n c = none) :
    Trace (TM.advance (rule m n entry)) (relabel Sum.inl a) (s + 1 + t) (relabel Sum.inr c) ∧
      TM.advance (rule m n entry) (relabel Sum.inr c) = none := by
  refine ⟨((first_trace m n entry first).trans (.single (handoff m n entry haltFirst))).trans
    (second_trace m n entry second), ?_⟩
  rw [second_step, haltSecond]
  rfl

/-- Transport a fence through a control-only relabeling that preserves traces
up to their original terminal time. -/
private theorem relabel_fenced {S T : Type} {lo hi : I → ℤ}
    {p : TM.Rule A S I} {p' : TM.Rule A T I} (f : S → T)
    (liftTrace : ∀ {x y t}, Trace (TM.advance p) x t y →
      Trace (TM.advance p') (relabel f x) t (relabel f y))
    {x y t} (h : FencedRun p lo hi x t y) :
    FencedRun p' lo hi (relabel f x) t (relabel f y) := by
  refine ⟨liftTrace h.1, fun u hu c hx i => ?_⟩
  obtain ⟨d, hd, _⟩ := trace_split h.1 hu
  rw [trace_endpoint_unique hx (liftTrace hd)]
  exact h.2 u hu d hd i

/-- A common fence for both phases also bounds the handoff and the whole
composite trace, so its cell count is independent of the number of passes. -/
theorem run_fenced {lo hi : I → ℤ} {a b : TM.Config A Q I} {c : TM.Config A R I} {s t : ℕ}
    (first : FencedRun m lo hi a s b) (haltFirst : TM.advance m b = none)
    (second : FencedRun n lo hi ⟨entry, b.tape⟩ t c) :
    FencedRun (rule m n entry) lo hi (relabel Sum.inl a) (s + 1 + t) (relabel Sum.inr c) := by
  have switched := Trace.single (handoff m n entry haltFirst)
  have handoffs : FencedRun (rule m n entry) lo hi (relabel Sum.inl b) 1
      (relabel Sum.inr ⟨entry, b.tape⟩) := by
    refine ⟨switched, fun u hu d h i => ?_⟩
    obtain rfl | rfl : u = 0 ∨ u = 1 := by omega
    · rw [trace_endpoint_unique h (.nil _)]
      exact first.2 s (by omega) b first.1 i
    · rw [trace_endpoint_unique h switched]
      exact first.2 s (by omega) b first.1 i
  exact ((relabel_fenced Sum.inl (first_trace m n entry) first).trans handoffs).trans
    (relabel_fenced Sum.inr (second_trace m n entry) second)

end TapeSequence

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleProgramLoader
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.CommonAlphabet.Align.side_step _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Duplicating the generated interpreter table

Both ROM heads start at cell zero. The loader copies all tags simultaneously to the
second tape, recognizes the first data-side blank, and rewinds to the origin tag.
On return the source head advances to the first row, and the duplicate stays at zero.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Universal.Loader

open IntegerMultiplication TM
variable {A I : Type}

private theorem atPos_move {X : Type} (f : ℤ → X) (p : ℤ) (m : Move) :
    (atPos f p).apply (f p,m) = atPos f (p+m.shift) := by
  simp only [atPos,Tape.apply,Tape.mk.injEq,true_and]
  funext k
  split
  · rename_i h; congr 1; omega
  · congr 1; omega

private theorem data_stay (d : Tape A) :
    (dataCell (I := I) d).apply ((dataCell d).view 0,.stay) = dataCell d := by
  simp only [dataCell,Tape.apply,Move.shift,add_zero,Tape.mk.injEq,true_and]
  funext k
  split <;> simp_all

private theorem write_copied (blank : A) (code : List (Tag A I)) (k : ℕ) :
    (atPos (copied blank code k) k).apply (absoluteWord blank code k,.right) =
      atPos (copied blank code (k+1)) (k+1) := by
  simp only [Tape.apply,atPos,Move.shift,Tape.mk.injEq,true_and,copied,Nat.cast_add,Nat.cast_one]
  funext i
  change (if i+1=0 then absoluteWord blank code k else
    if (k:ℤ)+(i+1)<k then absoluteWord blank code (k+(i+1)) else Sum.inl blank) =
    if (k:ℤ)+1+i<k+1 then absoluteWord blank code (k+1+i) else Sum.inl blank
  by_cases h : i+1=0
  · rw [ite_eq_left h,ite_eq_left (by omega),show (k:ℤ)+1+i = k by omega]
  · rw [ite_eq_right h,show (k:ℤ)+(i+1)=k+1+i by omega]
    by_cases l : (k:ℤ)+1+i < k
    · rw [ite_eq_left l,ite_eq_left (by omega)]
    · rw [ite_eq_right l,ite_eq_right (by omega)]

private theorem copied_full (blank : A) (code : List (Tag A I)) :
    copied blank code code.length = absoluteWord blank code := by
  funext z
  unfold copied
  split
  · rfl
  · rename_i h
    cases z with
    | negSucc r => omega
    | ofNat r =>
      change ¬(r:ℤ) < code.length at h
      have hr : code.length ≤ r := by omega
      simp [absoluteWord,Tape.loaded,List.getElem?_eq_none hr]

private theorem copied_zero (blank : A) (code : List (Tag A I)) :
    copied blank code 0 = absoluteWord blank ([] : List (Tag A I)) := by
  funext z
  cases z <;> simp [copied,absoluteWord,Tape.loaded]

private theorem step {q q' : Control} {d : I → Tape A} {s t s' t' : Tape (Letter A I)}
    {ms mt : Move} {write : Letter A I}
    (h : let v := fun i => ((state q d s t).tape i).view 0
      rule q v = issue v q' ms mt write)
    (hs : s.apply (s.view 0,ms) = s') (ht : t.apply (write,mt) = t') :
    advance rule (state q d s t) = some (state q' d s' t') := by
  change Option.map _ (rule q _) = _
  rw [h]
  simp only [issue,Option.map_some,Option.some.injEq]
  apply congrArg (Config.mk q')
  funext i
  cases i with
  | inl j => exact data_stay (d j)
  | inr j => cases j <;> assumption

private theorem word_move (blank : A) (code : List (Tag A I)) (k : ℤ) (m : Move) :
    (romWord blank code k).apply ((romWord blank code k).view 0,m) =
      romWord blank code (k+m.shift) := by
  simpa only [romWord,absoluteWord,atPos,add_zero] using atPos_move (absoluteWord blank code) k m

private theorem copy_one (blank : A) (code : List (Tag A I)) (d : I → Tape A)
    (k : ℕ) (hk : k < code.length) :
    advance rule (forward blank code d k) = some (forward blank code d (k+1)) := by
  have read : (romWord blank code k).view 0 = .inr code[k] := by
    simp [romWord,Tape.loaded,List.getElem?_eq_getElem hk]
  apply step (ms := .right) (mt := .right) (write := .inr code[k])
  · dsimp only [rule, state]
    rw [read]
  · simpa only [Move.shift,Nat.cast_add,Nat.cast_one] using word_move blank code k .right
  · have same : absoluteWord blank code k = .inr code[k] := by
      simpa only [romWord,absoluteWord,add_zero] using read
    simpa only [same,Nat.cast_add,Nat.cast_one] using write_copied blank code k

private theorem copy_turn (blank : A) (code : List (Tag A I)) (d : I → Tape A) :
    advance rule (forward blank code d code.length) = some (backward blank code d code.length) := by
  have read : (romWord blank code code.length).view 0 = .inl blank := by
    simp [romWord,Tape.loaded]
  unfold forward
  rw [copied_full]
  change advance rule (state .copy d (romWord blank code code.length) (romWord blank code code.length)) = _
  apply step (ms := .stay) (mt := .stay)
    (write := (romWord blank code code.length).view 0)
  · dsimp only [rule,state]
    rw [read]
  · simpa only [Move.shift,add_zero] using word_move blank code code.length .stay
  · simpa only [Move.shift,add_zero] using word_move blank code code.length .stay

private theorem rewind_one (blank : A) (code : List (Tag A I)) (d : I → Tape A)
    (k : ℕ) (h : fetch code (k+1 : ℕ) ≠ .origin) :
    advance rule (backward blank code d (k+1)) = some (backward blank code d k) := by
  have hne : (romWord blank code (↑(k+1 : ℕ))).view 0 ≠ .inr .origin := by
    intro e
    apply h
    change ((code.map Sum.inr)[k+1]?).getD (.inl blank) = .inr .origin at e
    rw [List.getElem?_map] at e
    change code[k+1]?.getD .endCode = .origin
    cases he : code[k+1]? <;> simp_all only [Option.map_none, Option.map_some, Option.getD_none, Option.getD_some, Sum.inr.injEq, reduceCtorEq]
  apply step (ms := .left) (mt := .left) (write := (romWord blank code (↑(k+1 : ℕ))).view 0)
  · dsimp only [rule,state]
    cases he : (romWord blank code (↑(k+1 : ℕ))).view 0 with
    | inl x => rfl
    | inr tag => cases tag <;> first | rfl | exact (hne he).elim
  · convert word_move blank code (↑(k+1 : ℕ)) .left using 1
    all_goals try with_reducible_and_instances rfl
    simp [Move.shift]
  · convert word_move blank code (↑(k+1 : ℕ)) .left using 1
    all_goals try with_reducible_and_instances rfl
    simp [Move.shift]

private theorem rewind_end (blank : A) (code : List (Tag A I)) (d : I → Tape A)
    (h : code.head? = some .origin) :
    advance rule (backward blank code d 0) = some (ready blank code d) := by
  have read : (romWord blank code 0).view 0 = .inr .origin := by
    cases code <;> simp_all [romWord,Tape.loaded]
  apply step (ms := .right) (mt := .stay) (write := (romWord blank code 0).view 0)
  · have read' : (romWord blank code (↑(0 : ℕ))).view 0 = .inr .origin := read
    dsimp only [rule,state]
    rw [read', read]
  · exact word_move blank code 0 .right
  · exact word_move blank code 0 .stay


private theorem safe_state (q : Control) (d : I → Tape A) (l : ℕ)
    (s t : Tape (Letter A I)) (hs : 0 ≤ s.pos ∧ s.pos ≤ l) (ht : 0 ≤ t.pos ∧ t.pos ≤ l) :
    safe d l (state q d s t) := by
  intro i
  cases i with
  | inl i => exact ⟨le_rfl,le_rfl⟩
  | inr i => cases i <;> assumption

private theorem single {d : I → Tape A} {l : ℕ} {x y : Config (Letter A I) Control (Index I)}
    (s : advance rule x = some y) (hx : safe d l x) (hy : safe d l y) :
    FencedRun rule (bound d 0) (bound d l) x 1 y := by
  refine ⟨Trace.single s, fun u hu z hz => ?_⟩
  rcases (show u=0 ∨ u=1 by omega) with rfl | rfl
  · have eq := trace_endpoint_unique hz (.nil x)
    exact eq ▸ hx
  · have eq := trace_endpoint_unique hz (Trace.single s)
    exact eq ▸ hy

private theorem empty {d : I → Tape A} {l : ℕ} {x : Config (Letter A I) Control (Index I)}
    (hx : safe d l x) : FencedRun rule (bound d 0) (bound d l) x 0 x := by
  refine ⟨.nil _,fun u hu z hz => ?_⟩
  have h : u=0 := by omega
  subst u
  exact (trace_endpoint_unique hz (.nil x)) ▸ hx

private theorem safe_forward (blank : A) (code : List (Tag A I)) (d : I → Tape A)
    (k : ℕ) (hk : k ≤ code.length) : safe d code.length (forward blank code d k) :=
  safe_state _ _ _ _ _ ⟨Int.natCast_nonneg _, by change (k:ℤ) ≤ code.length; exact_mod_cast hk⟩
    ⟨Int.natCast_nonneg _, by change (k:ℤ) ≤ code.length; exact_mod_cast hk⟩

private theorem safe_backward (blank : A) (code : List (Tag A I)) (d : I → Tape A)
    (k : ℕ) (hk : k ≤ code.length) : safe d code.length (backward blank code d k) :=
  safe_state _ _ _ _ _ ⟨Int.natCast_nonneg _, by change (k:ℤ) ≤ code.length; exact_mod_cast hk⟩
    ⟨Int.natCast_nonneg _, by change (k:ℤ) ≤ code.length; exact_mod_cast hk⟩

private theorem copy_run (blank : A) (code : List (Tag A I)) (d : I → Tape A)
    (k : ℕ) (hk : k ≤ code.length) :
    FencedRun rule (bound d 0) (bound d code.length)
      (forward blank code d 0) k (forward blank code d k) := by
  induction k with
  | zero => exact empty (safe_forward _ _ _ _ hk)
  | succ k ih =>
    exact (ih (by omega)).trans (single (copy_one blank code d k (by omega))
      (safe_forward _ _ _ _ (by omega)) (safe_forward _ _ _ _ hk))

private theorem rewind_run (blank : A) (code : List (Tag A I)) (d : I → Tape A)
    (hn : ∀ k : ℕ, 0 < k → fetch code k ≠ .origin) (k : ℕ) (hk : k ≤ code.length) :
    FencedRun rule (bound d 0) (bound d code.length)
      (backward blank code d k) k (backward blank code d 0) := by
  induction k with
  | zero => exact empty (safe_backward _ _ _ _ hk)
  | succ k ih =>
    simpa only [Nat.add_comm 1 k] using
      (single (rewind_one blank code d k (hn _ (by omega)))
        (safe_backward _ _ _ _ hk) (safe_backward _ _ _ _ (by omega))).trans (ih (by omega))

/-- Complete two-ROM installation with all physical moves and a simultaneous
bound on the heads in every prefix. `rule` is independent of the table size. -/
theorem load (blank : A) (code : List (Tag A I)) (d : I → Tape A)
    (h0 : code.head? = some .origin) (hn : ∀ k : ℕ, 0 < k → fetch code k ≠ .origin) :
    FencedRun rule (bound d 0) (bound d code.length)
      (initial blank code d) (2 * code.length + 2) (ready blank code d) := by
  have hlen : 1 ≤ code.length := by cases code <;> simp_all
  have first := copy_run blank code d code.length le_rfl
  have turn := single (copy_turn blank code d)
    (safe_forward _ _ _ _ le_rfl) (safe_backward _ _ _ _ le_rfl)
  have back := rewind_run blank code d hn code.length le_rfl
  have finish := single (rewind_end blank code d h0) (safe_backward _ _ _ _ (by omega))
    (safe_state _ _ _ _ _ (show (0:ℤ) ≤ 1 ∧ (1:ℤ) ≤ code.length from
      ⟨by decide, by exact_mod_cast hlen⟩)
      (show (0:ℤ) ≤ 0 ∧ (0:ℤ) ≤ code.length from ⟨le_rfl,Int.natCast_nonneg _⟩))
  have h := (((first.trans turn).trans back).trans finish)
  have init : forward blank code d 0 = initial blank code d := by
    simp only [forward,initial,copied_zero]
    rfl
  rwa [init,show code.length+1+code.length+1=2*code.length+2 by omega] at h

theorem load_program {m : ℕ} (blank : A) (machine : Rule A (Fin m) I)
    (rs : List (I → A)) (d : I → Tape A) :
    let code := program machine rs
    FencedRun rule (bound d 0) (bound d code.length)
      (initial blank code d) (2 * code.length + 2) (ready blank code d) :=
  load blank _ d rfl (fetch_no_origin machine rs)


end Universal.Loader

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleProgramLoaderRun
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Distinct cells across table installation and interpretation -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace TapeSequence

open IntegerMultiplication

/-- Handoff leaves all head positions fixed. The union of two per-machine
physical cell covers contains every position in the composite run. -/
theorem visitsAtMost {A Q R I : Type} (m : TM.Rule A Q I) (n : TM.Rule A R I) (entry : R)
    {a b : TM.Config A Q I} {z : TM.Config A R I} {s t S T : ℕ}
    (first : Trace (TM.advance m) a s b) (halt : TM.advance m b = none)
    (second : Trace (TM.advance n) ⟨entry,b.tape⟩ t z)
    (firstSpace : VisitsAtMost m a s S) (secondSpace : VisitsAtMost n ⟨entry,b.tape⟩ t T) :
    VisitsAtMost (rule m n entry) (relabel Sum.inl a) (s+1+t) (S+T) := by
  classical
  obtain ⟨set₁,h₁,f₁⟩ := firstSpace
  obtain ⟨set₂,h₂,f₂⟩ := secondSpace
  refine ⟨set₁ ∪ set₂, le_trans (Finset.card_union_le _ _) (Nat.add_le_add h₁ h₂), ?_⟩
  intro u hu c hc i
  by_cases small : u ≤ s
  · obtain ⟨x,hx,_⟩ := trace_split first small
    have eq := trace_endpoint_unique hc (first_trace m n entry hx)
    rw [eq]
    exact Finset.mem_union_left _ (f₁ u small x hx i)
  · have past : s+1 ≤ u := by omega
    let v := u-(s+1)
    have hv : v ≤ t := by dsimp [v]; omega
    obtain ⟨y,hy,_⟩ := trace_split second hv
    have swap := (first_trace m n entry first).trans (Trace.single (handoff m n entry halt))
    have ht := swap.trans (second_trace m n entry hy)
    rw [show s+1+v = u by dsimp [v]; omega] at ht
    rw [trace_endpoint_unique hc ht]
    exact Finset.mem_union_right _ (f₂ v hv y hy i)

end TapeSequence

namespace Universal.Loader

open IntegerMultiplication TM

theorem load_space {A I : Type} [Fintype I] {m : ℕ} (blank : A)
    (machine : Rule A (Fin m) I) (rs : List (I → A)) (d : I → Tape A) :
    let code := program machine rs
    VisitsAtMost rule (initial blank code d) (2 * code.length + 2)
      (Fintype.card I + 2 * (code.length + 1)) := by
  have h := (load_program blank machine rs d).visitsAtMost
  simpa [Fintype.sum_sum_type, bound, two_mul, Nat.add_comm, Nat.add_left_comm,
    Nat.add_assoc] using h

/-- A space certificate for the single-table input needs only one cell per data tape
and the two finite table intervals in addition to the interpreter's own cover. -/
theorem install_space {A I : Type} [Fintype I] [Finite A] {m : ℕ} (blank : A)
    (machine : Rule A (Fin m) I) (rs : List (I → A)) (d : I → Tape A)
    {z : Config (Letter A I) PC (Index I)} {t S : ℕ}
    (run : Trace (advance (Universal.rule blank))
      (loadedConf blank (program machine rs) d false .seek 1 0) t z)
    (space : VisitsAtMost (Universal.rule blank)
      (loadedConf blank (program machine rs) d false .seek 1 0) t S) :
    let code := program machine rs
    VisitsAtMost (installAndRun blank) (TapeSequence.relabel Sum.inl (initial blank code d))
      (2*code.length+3+t) (Fintype.card I + 2*(code.length+1) + S) := by
  have first := (load_program blank machine rs d).1
  have e : (⟨(false,.seek),(ready blank (program machine rs) d).tape⟩ :
      Config (Letter A I) PC (Index I)) = loadedConf blank (program machine rs) d false .seek 1 0 := by
    rw [ready_tapes]
    rfl
  rw [←e] at run space
  exact TapeSequence.visitsAtMost rule (Universal.rule blank) _ first (by rfl) run
    (load_space blank machine rs d) space


/-- Compiling one generated candidate table into the common interpreter preserves
a fixed candidate's time and space orders. All overhead constants are explicit
functions of the length of its finite transition table and the common tape count. -/
theorem install_halting_space_sharp {A I : Type} [Fintype I] [Finite A] {m : ℕ} (hm : 0 < m)
    (blank : A) (machine : Rule A (Fin m) I) (rs : List (I → A)) (complete : ∀ r, r ∈ rs)
    (d : I → Tape A) {z : Config A (Fin m) I} {t S : ℕ}
    (run : Trace (advance machine) ⟨⟨0,hm⟩,d⟩ t z) (halt : advance machine z = none)
    (candidateSpace : VisitsAtMost machine ⟨⟨0,hm⟩,d⟩ t S) :
    let code := program machine rs
    let K := 4*(code.length+1)
    let start := TapeSequence.relabel Sum.inl (initial blank code d)
    ∃ n finish, n ≤ 2*code.length+3 + K*(t+1) ∧
      Trace (advance (installAndRun blank)) start n finish ∧
      advance (installAndRun blank) finish = none ∧
      (∀ i, finish.tape (.inl i) = dataCell (z.tape i)) ∧
      VisitsAtMost (installAndRun blank) start n
        (Fintype.card I + 2*(code.length+1) + (S + 2*(code.length+2*K+1))) := by
  let code := program machine rs
  obtain ⟨v,w,hv,hw,hh,hd,hs⟩ := interpret_loaded_halting_space_sharp blank machine rs complete false
    run halt candidateSpace
  have start : loadedConf blank (program machine rs) d false .seek
      (rowAddress machine rs ⟨0,hm⟩) 0 = loadedConf blank code d false .seek 1 0 := by
    simp [code]
  change Trace (advance (Universal.rule blank))
    (loadedConf blank _ d false .seek (rowAddress machine rs ⟨0,hm⟩) 0) v w at hw
  change VisitsAtMost (Universal.rule blank)
    (loadedConf blank _ d false .seek (rowAddress machine rs ⟨0,hm⟩) 0) v _ at hs
  rw [start] at hw hs
  have cover := install_space blank machine rs d hw hs
  have e : (⟨(false,.seek),(ready blank code d).tape⟩ :
      Config (Letter A I) PC (Index I)) = loadedConf blank code d false .seek 1 0 := by
    rw [ready_tapes]
    rfl
  rw [← e] at hw
  obtain ⟨completeRun,halted⟩ := TapeSequence.run rule (Universal.rule blank) (false,.seek)
    (load_program blank machine rs d).1 (by rfl) hw hh
  exact ⟨_,_,Nat.add_le_add_left hv _,completeRun,halted,hd,cover⟩

end Universal.Loader

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleProgramReindex
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # CNumbering arbitrary finite controls for the candidate interpreter -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Universal.Reindex

open IntegerMultiplication
open TapeSequence (relabel)

variable {A Q R I : Type}

theorem advance (e : Q ≃ R) (m : TM.Rule A Q I) (x : TM.Config A Q I) :
    TM.advance (rule e m) (relabel e x) = (TM.advance m x).map (relabel e) := by
  simp [rule, TM.advance, relabel, Option.map_map, Function.comp_def]

theorem trace (e : Q ≃ R) (m : TM.Rule A Q I) {x y : TM.Config A Q I} {n : ℕ}
    (h : Trace (TM.advance m) x n y) :
    Trace (TM.advance (rule e m)) (relabel e x) n (relabel e y) := by
  induction h with
  | nil => exact .nil _
  | cons step _ ih => exact .cons (by rw [advance,step]; rfl) ih

theorem halt_iff (e : Q ≃ R) (m : TM.Rule A Q I) (x : TM.Config A Q I) :
    TM.advance (rule e m) (relabel e x) = none ↔ TM.advance m x = none := by simp [advance]

theorem visits (e : Q ≃ R) (m : TM.Rule A Q I) (x : TM.Config A Q I) (n s : ℕ)
    (h : VisitsAtMost m x n s) : VisitsAtMost (rule e m) (relabel e x) n s := by
  obtain ⟨cells,hcard,cover⟩ := h
  refine ⟨cells,hcard,?_⟩
  intro t ht z hz i
  have h' := trace e.symm _ hz
  exact cover t ht (relabel e.symm z) (by simpa using h') i

end Universal.Reindex

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetROMCells
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Additive physical-space overhead of a numbered ROM

The two physical program heads visit intervals bounded in terms of the table size.
The simulated bank contributes its original distinct cells with coefficient one.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Universal.Reindex
open IntegerMultiplication TM
variable {A Q I : Type} [Finite A] [Fintype I] {m : ℕ}

/-- One loader and interpreter execute every generated finite table. Reindexing
the candidate control preserves its output tape, visited-cell bound and step count.
The loader starts with the generated table on its source ROM. -/
theorem install_numbered_sharp (enum : Q ≃ Fin m) (entry : Q) (blank : A)
    (candidate : Rule A Q I) (reads : List (I → A)) (complete : ∀ r, r ∈ reads)
    (d : I → Tape A) {z : Config A Q I} {t S : ℕ}
    (run : Trace (TM.advance candidate) ⟨entry,d⟩ t z) (halt : TM.advance candidate z = none)
    (space : VisitsAtMost candidate ⟨entry,d⟩ t S) :
    let code := encode enum entry candidate reads
    let K := 4*(code.length+1)
    let init := TapeSequence.relabel Sum.inl (Loader.initial blank code d)
    ∃ n finish, n ≤ 2*code.length+3 + K*(t+1) ∧
      Trace (TM.advance (Loader.installAndRun blank)) init n finish ∧
      TM.advance (Loader.installAndRun blank) finish = none ∧
      (∀ i, finish.tape (.inl i) = dataCell (z.tape i)) ∧
      VisitsAtMost (Loader.installAndRun blank) init n
        (Fintype.card I + 2*(code.length+1) + (S + 2*(code.length+2*K+1))) := by
  let e := numbering enum entry
  have hm := Nat.zero_lt_of_lt (enum entry).isLt
  have hinit : TapeSequence.relabel e (⟨entry,d⟩ : Config A Q I) =
      (⟨⟨0,hm⟩,d⟩ : Config A (Fin m) I) := by simp [e,TapeSequence.relabel]
  have hr := trace e candidate run
  have hs := visits e candidate _ _ _ space
  rw [hinit] at hr hs
  exact Loader.install_halting_space_sharp hm blank (rule e candidate) reads complete d
    hr ((halt_iff e candidate z).2 halt) hs

end Universal.Reindex

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonTapes
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.CommonAlphabet.Align.side_step _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Extending a machine to a common set of physical tapes

Every extra head stays still and preserves the symbol under it. Thus embedding the old
tape indices preserves the exact step count. Each additional head contributes just its
initial position to the visited-cell count.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonTapes

open IntegerMultiplication TM
variable {A Q I J : Type} (e : I ↪ J)

theorem extend_off {B : Type} (f : I → B) (other : J → B) (j : J) (h : ¬ ∃ i, e i = j) :
    extend e f other j = other j := by simp [extend, h]

private theorem tape_skip (t : Tape A) : t.apply (t.view 0, .stay) = t := by
  cases t with
  | mk p v =>
    simp only [Tape.apply, Move.shift, add_zero, Tape.mk.injEq, true_and]
    funext i
    split <;> simp_all

theorem advance_config (m : Rule A Q I) (other : J → Tape A) (c : Config A Q I) :
    advance (rule e m) (config e other c) = (advance m c).map (config e other) := by
  simp only [advance, rule, config, Function.comp_def, extend_apply, Option.map_map]
  cases h : m c.pc (fun i => (c.tape i).view 0) with
  | none => rfl
  | some action =>
    rcases action with ⟨q, op⟩
    simp only [Option.map_some, Option.some.injEq, Config.mk.injEq, true_and]
    funext j
    by_cases h : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := h
      simp only [extend_apply]
    · simp only [extend_off e _ _ _ h, tape_skip]

theorem trace (m : Rule A Q I) (other : J → Tape A) {c f : Config A Q I} {t : ℕ}
    (h : Trace (advance m) c t f) :
    Trace (advance (rule e m)) (config e other c) t (config e other f) := by
  induction h with
  | nil => exact .nil _
  | cons h _ ih => exact .cons (by rw [advance_config, h]; rfl) ih

theorem reflectTrace (m : Rule A Q I) (other : J → Tape A) {c : Config A Q I}
    {f : Config A Q J} {t : ℕ} (h : Trace (advance (rule e m)) (config e other c) t f) :
    ∃ g, Trace (advance m) c t g ∧ config e other g = f := by
  generalize eq : config e other c = x at h
  induction h generalizing c with
  | nil => exact ⟨c, .nil _, eq⟩
  | cons step _ ih =>
    rw [← eq, advance_config] at step
    cases hv : advance m c with
    | none => simp [hv] at step
    | some c' =>
      obtain ⟨g, rest, rfl⟩ := ih (c := c') (by simpa [hv] using step)
      exact ⟨g, .cons hv rest, rfl⟩

theorem visits [Fintype J] (m : Rule A Q I) (other : J → Tape A) (c : Config A Q I) (t s : ℕ)
    (h : VisitsAtMost m c t s) :
    VisitsAtMost (rule e m) (config e other c) t (s + Fintype.card J) := by
  classical
  obtain ⟨v, hv, mem⟩ := h
  let f : I × ℤ → J × ℤ := fun z => (e z.1, z.2)
  let extra : J → J × ℤ := fun j => (j, (other j).pos)
  refine ⟨v.image f ∪ Finset.univ.image extra, ?_, ?_⟩
  · exact (Finset.card_union_le ..).trans (Nat.add_le_add (Finset.card_image_le.trans hv)
      (by simpa using (Finset.card_image_le (s := (Finset.univ : Finset J)) (f := extra))))
  · intro u hu x hx j
    obtain ⟨g, hg, rfl⟩ := reflectTrace e m other hx
    by_cases h : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := h
      apply Finset.mem_union_left
      simpa [config, f] using Finset.mem_image_of_mem f (mem u hu g hg i)
    · apply Finset.mem_union_right
      simp [config, extend_off e _ _ _ h, extra, Finset.mem_image]


end CommonTapes

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_Schedule
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Geometric dovetailing of fenced multiplication attempts

Round `s` runs indices `i = 0, …, s-1` from scratch for `2^(s-1-i)` interpreter
ticks each. Index zero is reserved for schoolbook multiplication. A round accepts
its first completed answer. Generation, input copying, splitting into chunks and
tentative output can all be states of the same tick function. A rejected attempt
(e.g. a fence crossing) has no answer. The results here concern the scheduling
algorithm on interpreter ticks and its accounting interface for physical costs.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Schedule

variable {σ α : Type*}

theorem tryFor_mono {tick : σ → Tick σ α} {b c : ℕ} {st : σ} {x : α}
    (hb : b ≤ c) (h : tryFor tick b st = some x) : tryFor tick c st = some x := by
  induction b generalizing c st with
  | zero => simp [tryFor] at h
  | succ b ih =>
    cases c with
    | zero => omega
    | succ c =>
      cases hstep : tick st with
      | abort => simp [tryFor, hstep] at h
      | done z => simpa [tryFor, hstep] using h
      | more st' =>
        simp only [tryFor, hstep] at h ⊢
        exact ih (Nat.le_of_succ_le_succ hb) h

theorem slots_has_answer {trial : ℕ → ℕ → Option α} (i d a : ℕ)
    (h : (trial (i+d) (2^a)).isSome) :
    (slots trial i (d+a+1)).isSome := by
  induction d generalizing i with
  | zero =>
    simp only [Nat.zero_add, Nat.add_zero] at h ⊢
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h
    simp [slots, hx]
  | succ d ih =>
    have hd : (d+1)+a+1 = (d+a+1)+1 := by omega
    rw [hd, slots]
    cases trial i (2^(d+a+1)) with
    | none => exact ih (i+1) (by rwa [show (i+1)+d = i+(d+1) by omega])
    | some => rfl

/-- By round `i + ceil(log₂ t) + 1` a candidate taking `t` ticks has had enough time,
unless an earlier candidate has already produced the answer. -/
theorem through_has_answer {tick : σ → Tick σ α} {start : ℕ → σ} {i t : ℕ} {x : α}
    (hrun : tryFor tick t (start i) = some x) :
    (through (fun j b => tryFor tick b (start j)) (i + Nat.clog 2 t + 1)).isSome := by
  let trial := fun j b => tryFor tick b (start j)
  have hslot : (slots trial 0 (i + Nat.clog 2 t + 1)).isSome := by
    apply slots_has_answer 0 i (Nat.clog 2 t)
    simp only [Nat.zero_add]
    change (tryFor tick (2 ^ Nat.clog 2 t) (start i)).isSome
    rw [tryFor_mono (Nat.le_pow_clog (by decide : 1 < 2) t) hrun]
    rfl
  change (through trial (i + Nat.clog 2 t + 1)).isSome
  rw [through]
  cases through trial (i + Nat.clog 2 t) with
  | none => exact hslot
  | some => rfl

theorem prefixCost_le {cost : ℕ → ℕ} (C : ℕ) (h : ∀ s, cost s ≤ C * 2^s) (s : ℕ) :
    prefixCost cost s + 2 * C ≤ 2 * C * 2^s := by
  induction s with
  | zero => simp [prefixCost]
  | succ s ih =>
    have hc := h (s+1)
    simp only [prefixCost, pow_succ] at hc ⊢
    nlinarith [mul_comm C (2^s : ℕ)]

theorem ceil_pow_le (t : ℕ) : 2 ^ Nat.clog 2 t ≤ 2 * (t+1) := by
  by_cases h : 1 < t
  · have hpred := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) h
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.clog_pos (by decide : 1 < 2) h).ne'
    rw [hk] at hpred ⊢
    simp only [Nat.pred_succ] at hpred
    rw [pow_succ]
    omega
  · simp only [Nat.clog_of_right_le_one (by omega : t ≤ 1), pow_zero]
    omega

/-- A successful candidate bounds the resources of the *same* schedule for every
choice of `i`. No information about its running time or index is passed to the
round scheduler. The finite prefix here is an upper bound on the time to its first answer. -/
theorem uniform_schedule_bound {tick : σ → Tick σ α} {start : ℕ → σ}
    {cost : ℕ → ℕ} {C i t : ℕ} {x : α}
    (hcost : ∀ s, cost s ≤ C * 2^s) (hrun : tryFor tick t (start i) = some x) :
    ∃ s, (through (fun j b => tryFor tick b (start j)) s).isSome ∧
      prefixCost cost s ≤ 8 * C * 2^i * (t+1) := by
  refine ⟨i + Nat.clog 2 t + 1, through_has_answer hrun, ?_⟩
  have h := prefixCost_le C hcost (i + Nat.clog 2 t + 1)
  calc
    _ ≤ 2 * C * 2 ^ (i + Nat.clog 2 t + 1) := by omega
    _ = (4 * C * 2^i) * 2 ^ Nat.clog 2 t := by rw [pow_succ, pow_add]; ring
    _ ≤ (4 * C * 2^i) * (2*(t+1)) := Nat.mul_le_mul_left _ (ceil_pow_le t)
    _ = _ := by ring

end Schedule

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleAsymptotic
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Worst-case time of one geometric schedule

The inputs at a given length form a finite type. The maximum is computed from
the same run-length function before a comparison candidate is chosen. Each
accuracy index selects a single candidate uniformly for all sufficiently
large inputs. The scheduler itself takes neither of those indices as input.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Schedule

open Filter

variable {X : ℕ → Type*} [∀ n, Fintype (X n)]

theorem le_worstTime (time : (n : ℕ) → X n → ℕ) (n : ℕ) (x : X n) :
    time n x ≤ worstTime time n := Finset.le_sup (Finset.mem_univ x)

/-- For each fixed `j`, one candidate succeeds on every sufficiently large
input within the indicated output-inclusive tick budget. The round costs and
the initial scan bound are absolute. A physical implementation can discharge
`hstop` by a trace to the first accepted answer. -/
theorem allEpsilonBounds_of_schedule {σ α : Type*}
    (tick : σ → Tick σ α) (start : (n : ℕ) → X n → ℕ → σ)
    (time : (n : ℕ) → X n → ℕ) (cost : (n : ℕ) → X n → ℕ → ℕ)
    (C D : ℕ)
    (hcost : ∀ n x s, cost n x s ≤ C * 2^s)
    (hstop : ∀ n x s,
      (through (fun i b => tryFor tick b (start n x i)) s).isSome →
      time n x ≤ D * (n + 1) + prefixCost (cost n x) s)
    (hfixed : ∀ j : ℕ, ∃ (i : ℕ) (H : ℝ), 0 ≤ H ∧
      ∀ᶠ n in atTop, ∀ x : X n, ∃ (t : ℕ) (v : α),
        tryFor tick t (start n x i) = some v ∧
        (t : ℝ) ≤ H * n * logScale n ^ ((1 : ℝ)/2 + 1/(j+2 : ℝ))) :
    AllEpsilonBounds (worstTime time) := by
  apply allEpsilonBounds_of_indexed
  intro j
  obtain ⟨i, H, hH, hsuccess⟩ := hfixed j
  let F : ℕ := 8*C*2^i
  let K : ℝ := (2*D + F*(H+1) + 1 : ℝ)
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K, hK, ?_⟩
  filter_upwards [hsuccess, eventually_ge_atTop (1:ℕ), tendsto_logScale.eventually_ge_atTop 1]
    with n hxn hn hlog
  let w := logScale n^((1:ℝ)/2 + 1/(j+2:ℝ))
  have hw : 1 ≤ w := Real.one_le_rpow hlog (by positivity)
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hnw : 1 ≤ (n:ℝ)*w := one_le_mul_of_one_le_of_one_le hn' hw
  -- An input attaining the maximum need only be chosen when the input type
  -- is inhabited; taking the natural-number floor also covers an empty type.
  have hbound (x : X n) : (time n x : ℝ) ≤ K*n*w := by
    obtain ⟨t,v,hrun,ht⟩ := hxn x
    obtain ⟨s, hdone, hs⟩ := uniform_schedule_bound (hcost n x) hrun
    have htime := (hstop n x s hdone).trans (Nat.add_le_add_left hs _)
    change time n x ≤ D*(n+1) + F*(t+1) at htime
    have htime' : (time n x : ℝ) ≤ (D:ℝ)*(n+1) + F*(t+1) := by exact_mod_cast htime
    change (t:ℝ) ≤ H*n*w at ht
    have hplus : (t:ℝ)+1 ≤ (H+1)*(n*w) := by linarith
    have hnplus : (n:ℝ)+1 ≤ 2*(n*w) := by
      nlinarith [le_mul_of_one_le_right (Nat.cast_nonneg n) hw]
    calc
      (time n x : ℝ) ≤ (D:ℝ)*(n+1) + F*(t+1) := htime'
      _ ≤ D*(2*(n*w)) + F*((H+1)*(n*w)) := by gcongr
      _ ≤ K*n*w := by dsimp only [K] <;> nlinarith
  have hfloor : worstTime time n ≤ ⌊K*n*w⌋₊ := by
    exact Finset.sup_le fun x _ => Nat.le_floor (hbound x)
  exact (by exact_mod_cast hfloor : (worstTime time n : ℝ) ≤ ⌊K*n*w⌋₊).trans
    (Nat.floor_le (by positivity))

end Schedule

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleCharges
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Geometric schedule charges including unary slot indices

In round `s` every slot has `i + a + 1 = s`. Visiting those unary indices,
allocating a clock and erasing it can therefore add a quadratic term to the
round's aggregate budget. The geometric budgets absorb this term, together
with the controller's two head sweeps per round.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Schedule

/-- The `k` remaining slots all belong to round `i+k`. -/
theorem slotCost_le_with_indices {charge : ℕ → ℕ → ℕ} {C : ℕ}
    (hc : ∀ i a, charge i a ≤ C * (2^a + i + a + 1)) (i k : ℕ) :
    slotCost charge i k + C ≤ C * (2^k + k * (i+k)) := by
  induction k generalizing i with
  | zero => simp [slotCost]
  | succ k ih =>
    have h := Nat.add_le_add (hc i k) (ih (i+1))
    simp only [slotCost, Nat.add_assoc] at h ⊢
    convert h using 1
    all_goals try with_reducible_and_instances rfl
    simp [pow_succ]
    ring

private theorem index_sweeps_le (s : ℕ) : s^2 + 2*s + 3 ≤ 3*2^s := by
  induction s with
  | zero => decide
  | succ s ih =>
    rw [pow_succ (2 : ℕ)]
    nlinarith

/-- The round includes the attempt charges and the `2*s` physical transitions
of the controller. The constant is independent of the round and the index. -/
theorem round_charge_le {charge : ℕ → ℕ → ℕ} {C : ℕ}
    (hc : ∀ i a, charge i a ≤ C * (2^a + i + a + 1)) (s : ℕ) :
    slotCost charge 0 s + 2*s ≤ 4*(C+1)*2^s := by
  have h := slotCost_le_with_indices hc 0 s
  simp only [Nat.zero_add, ← pow_two] at h
  have hs := index_sweeps_le s
  have hs' : s^2 ≤ 3*2^s := by omega
  nlinarith [Nat.mul_le_mul_left C hs']

/-- A fallback at index zero with a polynomial tick bound limits the largest
round (and hence both physical controller offsets) needed to see an answer. -/
theorem polynomial_fallback_round {σ α : Type*} {tick : σ → Tick σ α} {start : ℕ → σ}
    {t K n p : ℕ} {x : α} (hrun : tryFor tick t (start 0) = some x)
    (ht : t ≤ K * (n+1)^p) :
    ∃ s ≤ Nat.clog 2 K + p * Nat.clog 2 (n+1) + 1,
      (through (fun j b => tryFor tick b (start j)) s).isSome := by
  have hb : 1 < (2 : ℕ) := by decide
  refine ⟨Nat.clog 2 t + 1, Nat.add_le_add_right ((Nat.clog_le_iff_le_pow hb).2 ?_) 1, ?_⟩
  · rw [pow_add, Nat.mul_comm p, pow_mul]
    exact ht.trans (Nat.mul_le_mul (Nat.le_pow_clog hb K)
      (Nat.pow_le_pow_left (Nat.le_pow_clog hb (n+1)) p))
  · simpa using through_has_answer hrun

end Schedule

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleForever
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Unbounded finite prefixes of a deterministic tape computation -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Universal
open IntegerMultiplication TM
variable {A Q I : Type}

theorem runsForever_iff (m : Rule A Q I) (x : Config A Q I) :
    RunsForever m x ↔ ¬∃ t y, Trace (advance m) x t y ∧ advance m y = none := by
  constructor
  · rintro forever ⟨t,y,run,halt⟩
    obtain ⟨z,long⟩ := forever (t+1)
    obtain ⟨w,first,tail⟩ := trace_split long (show t ≤ t+1 by omega)
    rw [← trace_endpoint_unique run first] at tail
    have last : Trace (advance m) y 1 z := by simpa using tail
    have dead {v : Config A Q I} {k : ℕ} (h : Trace (advance m) y k v) : k = 0 := by
      cases h with
      | nil => rfl
      | cons h _ => rw [halt] at h; contradiction
    exact Nat.one_ne_zero (dead last)
  · intro live n
    induction n with
    | zero => exact ⟨x,.nil _⟩
    | succ n ih =>
      obtain ⟨y,first⟩ := ih
      cases h : advance m y with
      | none => exact (live ⟨n,y,first,h⟩).elim
      | some z => exact ⟨z,first.trans (.single h)⟩

theorem runsForever_of_long {m : Rule A Q I} {x : Config A Q I}
    (long : ∀ n, ∃ t ≥ n, ∃ y, Trace (advance m) x t y) : RunsForever m x := by
  intro n
  obtain ⟨t,ht,y,run⟩ := long n
  obtain ⟨z,hz,_⟩ := trace_split run ht
  exact ⟨z,hz⟩

end Universal

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorCode
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Effective generation of a finite ROM word

A computable family of finite words has one index-to-word program in the
list instruction language compiled by Mathlib's Turing-machine construction.
The emitted list contains the symbols of the word in order.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator

open Turing.ToPartrec

private theorem scalar_code (f : ℕ → ℕ) (hf : Computable f) :
    ∃ c : Code, ∀ i, c.eval [i] = Part.some [f i] := by
  obtain ⟨c, hc⟩ := Code.exists_code (Nat.Partrec'.part_iff₁.mpr hf)
  exact ⟨c, fun i => hc (List.Vector.cons i List.Vector.nil)⟩

private theorem scalar_code₂ (f : ℕ → ℕ → ℕ) (hf : Computable₂ f) :
    ∃ c : Code, ∀ i j, c.eval [i,j] = Part.some [f i j] := by
  obtain ⟨c,hc⟩ := Code.exists_code
    ((Nat.Partrec'.part_iff₂ (f := fun i j => Part.some (f i j))).mpr hf)
  exact ⟨c, fun i j => hc (List.Vector.cons i (List.Vector.cons j List.Vector.nil))⟩

private theorem listStep_zero (element : Code) (i : ℕ) (suffix : List ℕ) :
    (listStep element).eval (0 :: i :: suffix) = Part.some (0 :: suffix) := by
  simp [listStep]

set_option backward.isDefEq.respectTransparency false in
private theorem listStep_succ (f : ℕ → ℕ → ℕ) (element : Code)
    (he : ∀ j i, element.eval [j,i] = Part.some [f j i])
    (j i : ℕ) (suffix : List ℕ) :
    (listStep element).eval ((j+1) :: i :: suffix) =
      Part.some (1 :: j :: i :: f j i :: suffix) := by
  simp [listStep,he,Bind.bind,Part.bind_some,Part.pure_eq_some]

private theorem fill_suffix (f : ℕ → List ℕ) (element : Code)
    (he : ∀ j i, element.eval [j,i] = Part.some [(f i).getD j 0])
    (i j : ℕ) (hj : j ≤ (f i).length) :
    (Code.fix (listStep element)).eval (j :: i :: (f i).drop j) = Part.some (f i) := by
  rw [Part.eq_some_iff,Code.fix_eval]
  induction j with
  | zero =>
    apply PFun.mem_fix_iff.mpr (Or.inl ?_)
    rw [listStep_zero]
    simp
  | succ j ih =>
    have hj' : j < (f i).length := hj
    refine PFun.mem_fix_iff.mpr (Or.inr ⟨j :: i :: (f i).drop j, ?_, ih hj'.le⟩)
    rw [listStep_succ _ _ he]
    simp only [Part.map_some,List.headI_cons,one_ne_zero,ite_false, if_false,List.tail_cons,
      Part.mem_some_iff,Sum.inr.injEq,List.cons.injEq,true_and]
    rw [List.drop_eq_getElem_cons hj']
    simp [List.getD,hj']

set_option backward.isDefEq.respectTransparency false in
/-- The single compiled program emits the full generated record stream for any index. -/
theorem exists_list_code (f : ℕ → List ℕ) (hf : Computable f) :
    ∃ c : Code, ∀ i, c.eval [i] = Part.some (f i) := by
  obtain ⟨len, hlen⟩ := scalar_code _ (Computable.list_length.comp hf)
  have indexed : Computable₂ (fun j i => (f i).getD j 0) :=
    ((Primrec.list_getD 0).to_comp.comp (hf.comp Computable.snd) Computable.fst).to₂
  obtain ⟨elt, helt⟩ := scalar_code₂ _ indexed
  refine ⟨.comp (.fix (listStep elt)) (.cons len .id), fun i => ?_⟩
  have h := fill_suffix f elt helt i (f i).length le_rfl
  simpa [hlen,Bind.bind,Part.bind_some,Part.pure_eq_some] using h

private theorem countStep_stop (acc : ℕ) :
    countStep.eval [acc,1] = Part.some [0,acc] := by
  simp [countStep]

private theorem countStep_more (acc : ℕ) (rest : List ℕ) :
    countStep.eval (acc :: 0 :: rest) = Part.some (1 :: (acc+1) :: rest) := by
  simp [countStep]

private theorem count_unary (i acc : ℕ) :
    (Code.fix countStep).eval (acc :: unaryInput i) = Part.some [acc + i] := by
  rw [Part.eq_some_iff,Code.fix_eval]
  induction i generalizing acc with
  | zero =>
    apply PFun.mem_fix_iff.mpr (Or.inl ?_)
    rw [show acc :: unaryInput 0 = [acc,1] from rfl,countStep_stop]
    simp
  | succ j ih =>
    refine PFun.mem_fix_iff.mpr (Or.inr ⟨(acc+1) :: unaryInput j, ?_, ?_⟩)
    · rw [show unaryInput (j+1) = 0 :: unaryInput j by simp [unaryInput,List.replicate_succ],
        countStep_more]
      simp
    · simpa only [show acc + 1 + j = acc + (j+1) by omega] using ih (acc+1)

set_option backward.isDefEq.respectTransparency false in
/-- One list program reads the scheduler's unary index, converts it to the scalar
index, and emits its whole generated ROM word. -/
theorem exists_unary_list_code (f : ℕ → List ℕ) (hf : Computable f) :
    ∃ c : Code, ∀ i, c.eval (unaryInput i) = Part.some (f i) := by
  obtain ⟨gen,hgen⟩ := exists_list_code f hf
  refine ⟨.comp gen (.comp (.fix countStep) .zero'), fun i => ?_⟩
  simp only [Code.comp_eval,Code.zero'_eval,Part.pure_eq_some,Part.bind_eq_bind,
    Part.bind_some,count_unary,Nat.zero_add,hgen]

end Generator

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorInput
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.CommonAlphabet.Align.side_step _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Physical preparation of the generator's unary input

The two-tape adapter copies the index marks and appends the encoded positive
terminator. A reverse scan on the read-only source restores both heads to
their initial positions. The source word may start at any absolute address.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.Input
open IntegerMultiplication TM

variable {D : Type}

theorem trList_input (j : ℕ) :
    Turing.PartrecToTM2.trList (unaryInput j) =
      word Turing.PartrecToTM2.Γ'.cons .bit1 j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show unaryInput (j+1) = 0 :: unaryInput j by simp [unaryInput,List.replicate_succ]]
    simp [ih,word,List.replicate_succ]

theorem map_trList_input (f : Turing.PartrecToTM2.Γ' → D) (j : ℕ) :
    (Turing.PartrecToTM2.trList (unaryInput j)).map f = word (f .cons) (f .bit1) j := by
  simp [trList_input,word]

private theorem move_at (H p : ℤ) (f : ℤ → D) (m : Move) :
    (atOffset H p f).apply (f p,m) = atOffset H (p+m.shift) f := by
  simp only [atOffset,Tape.apply,add_assoc,Tape.mk.injEq,true_and]
  funext k
  split
  · rename_i e; congr 1; omega
  · congr 1; omega

private theorem write_at (blank : D) (w : List D) (p : ℕ) (m : Move) :
    (atOffset 0 p (partialWord blank w p)).apply ((Tape.loaded blank w).view p,m) =
      atOffset 0 (p+m.shift) (partialWord blank w (p+1)) := by
  simp only [atOffset,Tape.apply,zero_add,Tape.mk.injEq,true_and]
  funext k
  simp only [partialWord,Nat.cast_add,Nat.cast_one]
  by_cases h : k+m.shift = 0
  · rw [ite_eq_left h,show (p:ℤ)+m.shift+k=p by omega,ite_eq_left (by omega)]
  · rw [ite_eq_right h,show (p:ℤ)+(k+m.shift)=p+m.shift+k by omega]
    by_cases l : (p:ℤ)+m.shift+k < p
    · rw [ite_eq_left l,ite_eq_left (by omega)]
    · rw [ite_eq_right l,ite_eq_right (by omega)]

private theorem partial_full (blank : D) (w : List D) :
    partialWord blank w w.length = (Tape.loaded blank w).view := by
  funext z
  unfold partialWord
  split
  · rfl
  · rename_i h
    cases z with
    | negSucc n => omega
    | ofNat n =>
      change ¬(n:ℤ) < w.length at h
      have h' : w.length ≤ n := by omega
      simp [Tape.loaded,List.getElem?_eq_none h']

private theorem partial_empty (blank : D) (w : List D) :
    partialWord blank w 0 = (Tape.loaded blank []).view := by
  funext z
  cases z with
  | negSucc n => simp [partialWord,Tape.loaded]
  | ofNat n => simp [partialWord,Tape.loaded]

variable (blank mark cons one : D) (H : ℤ) (j : ℕ)

private theorem read_mark (k : ℕ) (hk : k < j) :
    (source blank mark H j).view k = mark := by
  simp [source,Tape.loaded,List.getElem?_replicate,hk]

private theorem read_blank :
    (source blank mark H j).view j = blank := by
  simp [source,Tape.loaded,List.getElem?_replicate]

private theorem read_cons (k : ℕ) (hk : k < j) :
    (Tape.loaded blank (word cons one j)).view k = cons := by
  simp [word,Tape.loaded,List.getElem?_append,
    List.getElem?_replicate,hk]

private theorem read_one :
    (Tape.loaded blank (word cons one j)).view j = one := by
  simp [word,Tape.loaded]

private theorem read_last :
    (Tape.loaded blank (word cons one j)).view (j+1 : ℕ) = cons := by
  change ((List.replicate j cons ++ [one,cons])[j+1]?).getD blank = cons
  simp

variable [DecidableEq D]
local notation "M" => rule mark cons one
private theorem step {q q' : Control} {s d s' d' : Tape D} {ms md : Move} {v : D}
    (h : M q (fun i => ((pair q s d).tape i).view 0) =
      issue (fun i => ((pair q s d).tape i).view 0) q' ms md v)
    (hs : s.apply (s.view 0,ms) = s') (hd : d.apply (v,md) = d') :
    advance M (pair q s d) = some (pair q' s' d') := by
  unfold advance
  rw [show (pair q s d).pc=q from rfl,h]
  simp only [issue,Option.map_some,Option.some.injEq,pair,Config.mk.injEq,true_and]
  funext i
  cases i <;> assumption

private theorem forward (k : ℕ) (hk : k < j) :
    advance M (pair .copy (src blank mark H j k) (dst blank cons one j k k)) =
      some (pair .copy (src blank mark H j (k+1 : ℕ)) (dst blank cons one j (k+1 : ℕ) (k+1))) := by
  apply step (ms := .right) (md := .right) (v := cons)
  · simp only [rule,pair,atOffset,add_zero,read_mark blank mark H j k hk,ite_true, if_true]
  · simpa [src,atOffset,Move.shift] using move_at H k (source blank mark H j).view .right
  · simpa only [read_cons blank cons one j k hk,Move.shift,Nat.cast_add,Nat.cast_one]
      using write_at blank (word cons one j) k .right

private theorem forward_scan (k : ℕ) (hk : k ≤ j) :
    Trace (advance M) (pair .copy (src blank mark H j 0) (dst blank cons one j 0 0)) k
      (pair .copy (src blank mark H j k) (dst blank cons one j k k)) := by
  induction k with
  | zero => exact .nil _
  | succ k ih =>
    exact (ih (by omega)).trans (.single (forward blank mark cons one H j k hk))

private theorem back_step (k : ℕ) (hk : k < j) :
    advance M (pair .rewind (src blank mark H j k) (endDst blank cons one j k)) =
      some (pair .rewind (src blank mark H j ((k:ℤ)-1)) (endDst blank cons one j ((k:ℤ)-1))) := by
  apply step (ms := .left) (md := .left) (v := (endDst blank cons one j k).view 0)
  · simp only [rule,pair,atOffset,add_zero,read_mark blank mark H j k hk,ite_true, if_true]
  · simpa [src,atOffset,Move.shift,sub_eq_add_neg] using move_at H k (source blank mark H j).view .left
  · simpa [endDst,atOffset,Move.shift,sub_eq_add_neg] using
      move_at 0 k (Tape.loaded blank (word cons one j)).view .left

private theorem back_scan (k : ℕ) (hk : k ≤ j) :
    Trace (advance M) (pair .rewind (src blank mark H j ((k:ℤ)-1)) (endDst blank cons one j ((k:ℤ)-1))) k
      (pair .rewind (src blank mark H j (-1)) (endDst blank cons one j (-1))) := by
  induction k with
  | zero => exact .nil _
  | succ k ih =>
    rw [show ((k+1:ℕ):ℤ)-1 = (k:ℤ) by omega]
    simpa only [Nat.one_add] using Trace.cons (back_step blank mark cons one H j k hk) (ih (by omega))

private theorem delimiter (distinct : blank ≠ mark) :
    advance M (pair .copy (src blank mark H j j) (dst blank cons one j j j)) =
      some (pair .last (src blank mark H j j) (dst blank cons one j (j+1 : ℕ) (j+1))) := by
  apply step (ms := .stay) (md := .right) (v := one)
  · simp only [rule,pair,atOffset,add_zero,read_blank blank mark H j,distinct,ite_false, if_false]
  · simpa [src,atOffset,Move.shift] using move_at H j (source blank mark H j).view .stay
  · simpa only [read_one blank cons one j,Move.shift,Nat.cast_add,Nat.cast_one]
      using write_at blank (word cons one j) j .right

private theorem trailer :
    advance M (pair .last (src blank mark H j j) (dst blank cons one j (j+1 : ℕ) (j+1))) =
      some (pair .turn (src blank mark H j j) (endDst blank cons one j j)) := by
  apply step (ms := .stay) (md := .left) (v := cons)
  · rfl
  · simpa [src,atOffset,Move.shift] using move_at H j (source blank mark H j).view .stay
  · have sw : (word cons one j).length = j+1+1 := by simp [word]
    have w := write_at blank (word cons one j) (j+1) .left
    rw [read_last blank cons one j,← sw,partial_full] at w
    simpa [Move.shift] using w

private theorem turn :
    advance M (pair .turn (src blank mark H j j) (endDst blank cons one j j)) =
      some (pair .rewind (src blank mark H j ((j:ℤ)-1)) (endDst blank cons one j ((j:ℤ)-1))) := by
  apply step (ms := .left) (md := .left) (v := (endDst blank cons one j j).view 0)
  · rfl
  · simpa [src,atOffset,Move.shift,sub_eq_add_neg] using move_at H j (source blank mark H j).view .left
  · simpa [endDst,atOffset,Move.shift,sub_eq_add_neg] using
      move_at 0 j (Tape.loaded blank (word cons one j)).view .left

private theorem stop (distinct : blank ≠ mark) :
    advance M (pair .rewind (src blank mark H j (-1)) (endDst blank cons one j (-1))) =
      some (pair .done (src blank mark H j 0) (endDst blank cons one j 0)) := by
  apply step (ms := .right) (md := .right) (v := (endDst blank cons one j (-1)).view 0)
  · have e : (source blank mark H j).view (-1) = blank := rfl
    simp only [rule,pair,atOffset,add_zero,e,distinct,ite_false, if_false]
  · simpa [src,atOffset,Move.shift] using move_at H (-1) (source blank mark H j).view .right
  · simpa [endDst,atOffset,Move.shift] using
      move_at 0 (-1) (Tape.loaded blank (word cons one j)).view .right

/-- The index and generator heads return exactly to their initial locations. -/
theorem run (distinct : blank ≠ mark) :
    Trace (advance M) (pair .copy (source blank mark H j) (Tape.loaded blank [])) (2*j+4)
      (pair .done (source blank mark H j) (Tape.loaded blank (word cons one j))) := by
  have full := (forward_scan blank mark cons one H j j (by rfl)).trans
    ((Trace.single (delimiter blank mark cons one H j distinct)).trans
    ((Trace.single (trailer blank mark cons one H j)).trans
    ((Trace.single (turn blank mark cons one H j)).trans
    ((back_scan blank mark cons one H j j (by rfl)).trans
      (Trace.single (stop blank mark cons one H j distinct))))))
  have start : src blank mark H j 0 = source blank mark H j := by
    simp only [src,atOffset,add_zero,zero_add,source]
  have empty : dst blank cons one j 0 0 = Tape.loaded blank [] := by
    simp [dst,partial_empty,atOffset,Tape.loaded]
  have out : endDst blank cons one j 0 = Tape.loaded blank (word cons one j) := by
    simp [endDst,atOffset,Tape.loaded]
  rw [start,empty,out] at full
  convert full using 1
  all_goals try with_reducible_and_instances rfl
  omega

theorem halted :
    advance M (pair .done (source blank mark H j) (Tape.loaded blank (word cons one j))) = none := rfl

/-- The total number of visited cells on both tapes is linear in the unary input,
independently of the absolute address of its first mark. -/
theorem space :
    VisitsAtMost M (pair .copy (source blank mark H j) (Tape.loaded blank [])) (2*j+4) (8*j+18) := by
  let x := pair .copy (source blank mark H j) (Tape.loaded blank [])
  let t := 2*j+4
  let lo (i : Bool) := (x.tape i).pos - (t:ℤ)
  let hi (i : Bool) := (x.tape i).pos + (t:ℤ)
  have hs := visitsAtMost_of_tape_fences (m := M) (init := x) (steps := t) lo hi (by
    intro u hu c run i
    have e := head_excursion run i
    dsimp [lo,hi]
    omega)
  convert hs using 1
  all_goals try with_reducible_and_instances rfl
  simp [lo,hi,t]
  omega

end Generator.Input

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorTM2
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_pop _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_push _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_skip
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Compiling effectively generated candidates onto P192 tapes

Mathlib's TM2 semantics evaluates a finite expression of stack instructions per
step. Here every push, pop, read, branch and jump is a separate P192 stack-machine
step. A finite set of supported Mathlib labels gives a finite physical control
by retaining only the subexpressions occurring at those labels.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorTM2
open IntegerMultiplication Turing Function
variable {A K Λ σ : Type}

variable (M : Λ → Stmt A K Λ σ) (S : Finset Λ)

private theorem ptr_val {q : Option (Stmt A K Λ σ)} (h : q ∈ TM2.stmts M S) :
    (ptr M S q).val = q := by simp [ptr,h]

variable [DecidableEq K]

private theorem perform_modify (i : K) (a : SM.Action A) (r : K → List A) :
    (fun k => (modify i a k).perform (r k)) = Function.update r i (a.perform (r i)) := by
  funext k
  by_cases h : k = i <;> simp [modify,Function.update_apply,h,SM.Action.perform]

private theorem one (q : Stmt A K Λ σ) (v : σ) (r : K → List A)
    (hq : some q ∈ TM2.stmts M S) (q' : Option (Stmt A K Λ σ)) (v' : σ)
    (a : K → SM.Action A) (r' : K → List A)
    (step : compile M S (⟨some q,hq⟩,v) (fun k => (r k).head?) = some ((ptr M S q',v'),a))
    (hr : (fun k => (a k).perform (r k)) = r') :
    SM.advance (compile M S) (atSite M S (ptr M S (some q)) v r) =
      some (atSite M S (ptr M S q') v' r') := by
  have hh : ptr M S (some q) = ⟨some q,hq⟩ := Subtype.ext (ptr_val M S hq)
  rw [hh]
  unfold SM.advance
  change (compile M S (⟨some q,hq⟩,v) _).map _ = _
  rw [show SM.tops (atSite M S ⟨some q,hq⟩ v r) = (fun k => (r k).head?) from rfl,step]
  exact congrArg some (congrArg (SM.Config.mk (ptr M S q',v')) hr)

/-- Execute one entire finite TM2 expression, accounting for every instruction. -/
theorem runAux (q : Stmt A K Λ σ) (hq : some q ∈ TM2.stmts M S) (v : σ) (r : K → List A) :
    ∃ t, Trace (SM.advance (compile M S)) (atSite M S (ptr M S (some q)) v r) t
      (cfg M S (TM2.stepAux q v r)) := by
  classical
  induction q generalizing v r with
  | push i f q ih =>
    have hq' := TM2.stmts_trans (q₁ := q) (by simp [TM2.stmts₁,TM2.stmts₁_self]) hq
    obtain ⟨t,tr⟩ := ih hq' v (Function.update r i (f v :: r i))
    exact ⟨_,Trace.cons (one M S _ v r hq _ _ _ _ rfl (perform_modify _ _ _)) tr⟩
  | peek i f q ih =>
    have hq' := TM2.stmts_trans (q₁ := q) (by simp [TM2.stmts₁,TM2.stmts₁_self]) hq
    obtain ⟨t,tr⟩ := ih hq' (f v (r i).head?) r
    exact ⟨_,Trace.cons (one M S _ v r hq _ _ _ _ rfl rfl) tr⟩
  | pop i f q ih =>
    have hq' := TM2.stmts_trans (q₁ := q) (by simp [TM2.stmts₁,TM2.stmts₁_self]) hq
    obtain ⟨t,tr⟩ := ih hq' (f v (r i).head?) (Function.update r i (r i).tail)
    exact ⟨_,Trace.cons (one M S _ v r hq _ _ _ _ rfl (perform_modify _ _ _)) tr⟩
  | load f q ih =>
    have hq' := TM2.stmts_trans (q₁ := q) (by simp [TM2.stmts₁,TM2.stmts₁_self]) hq
    obtain ⟨t,tr⟩ := ih hq' (f v) r
    exact ⟨_,Trace.cons (one M S _ v r hq _ _ _ _ rfl rfl) tr⟩
  | branch f p q ihp ihq =>
    have h₁ := TM2.stmts_trans (q₁ := p) (by simp [TM2.stmts₁,TM2.stmts₁_self]) hq
    have h₂ := TM2.stmts_trans (q₁ := q) (by simp [TM2.stmts₁,TM2.stmts₁_self]) hq
    cases hv : f v with
    | false =>
      obtain ⟨t,tr⟩ := ihq h₂ v r
      simp only [TM2.stepAux,hv,Bool.cond_false]
      exact ⟨_,Trace.cons (one M S _ v r hq (some q) v (fun _ => .skip) r (by simp [compile,hv]) rfl) tr⟩
    | true =>
      obtain ⟨t,tr⟩ := ihp h₁ v r
      simp only [TM2.stepAux,hv,Bool.cond_true]
      exact ⟨_,Trace.cons (one M S _ v r hq (some p) v (fun _ => .skip) r (by simp [compile,hv]) rfl) tr⟩
  | goto f => exact ⟨1,Trace.single (one M S _ v r hq _ _ _ _ rfl rfl)⟩
  | halt => exact ⟨1,Trace.single (one M S _ v r hq _ _ _ _ rfl rfl)⟩

omit [DecidableEq K] in
private theorem mem_root {l : Λ} (h : l ∈ S) : some (M l) ∈ TM2.stmts M S := by
  classical
  simp only [TM2.stmts,Finset.some_mem_insertNone,Finset.mem_biUnion]
  exact ⟨l,h,TM2.stmts₁_self⟩

/-- A finitely supported TM2 run yields an ordinary finite P192 stack trace. -/
theorem run [Inhabited Λ] (support : TM2.Supports M S) {x y : Source A K Λ σ}
    (hx : x.l ∈ Finset.insertNone S) (reach : StateTransition.Reaches (TM2.step M) x y) :
    ∃ t, Trace (SM.advance (compile M S)) (cfg M S x) t (cfg M S y) := by
  obtain ⟨_,t,hr⟩ : y.l ∈ Finset.insertNone S ∧ ∃ t,
      Trace (SM.advance (compile M S)) (cfg M S x) t (cfg M S y) := by
    induction reach with
    | refl => exact ⟨hx,0,.nil _⟩
    | @tail u y _ step ih =>
      obtain ⟨hu,n,tr⟩ := ih
      refine ⟨TM2.step_supports M support step hu,?_⟩
      obtain ⟨label,v,r⟩ := u
      cases label with
      | none => simp [TM2.step] at step
      | some label =>
        have hl : label ∈ S := Finset.some_mem_insertNone.mp hu
        have hstep : y = TM2.stepAux (M label) v r := by simpa [TM2.step] using step.symm
        subst y
        obtain ⟨k,tail⟩ := runAux M S (M label) (mem_root M S hl) v r
        exact ⟨_,tr.trans tail⟩
  exact ⟨t,hr⟩

theorem halt (v : σ) (r : K → List A) :
    SM.advance (compile M S) (cfg M S (TM2.Cfg.mk none v r)) = none := by
  unfold SM.advance
  simp [cfg,atSite,compile,ptr,TM2.stmts]

end GeneratorTM2

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorExecution
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Actual four-tape generation from a recursive template search

For fixed code and fixed input index, a halting recursive computation has a
finite generation time and visits a finite number of physical cells. Both
bounds can be charged to the attempted simulation.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator
open IntegerMultiplication Turing Turing.ToPartrec Turing.PartrecToTM2
open GeneratorTM2

theorem finite_physical_control (c : Code) : Finite (SM.PC Γ' (Control c) K') := by infer_instance

/-- Compiled generation on genuine tape configurations. At return only the main
stack contains the output digits, and all auxiliary tapes and heads are restored. -/
theorem code_execution (c : Code) (w out : List ℕ) (hh : out ∈ c.eval w) :
    ∃ t, Trace (TM.advance (rule c)) (initial c w) t (finalCfg c w out) ∧
      TM.advance (rule c) (finalCfg c w out) = none ∧
      VisitsAtMost (rule c) (initial c w) t (4 * (2*t+1)) := by
  let M := PartrecToTM2.tr
  let x := PartrecToTM2.init c w
  let y := PartrecToTM2.halt out
  let _ : Inhabited Λ' := ⟨trNormal c .halt⟩
  have support : TM2.Supports M (sites c) := tr_supports c .halt
  have hreach : StateTransition.Reaches (TM2.step M) x y := by
    apply (StateTransition.mem_eval.mp ?_).1
    rw [tr_eval]
    exact Part.mem_map PartrecToTM2.halt hh
  have hmem : x.l ∈ Finset.insertNone (sites c) := Finset.some_mem_insertNone.mpr support.1
  obtain ⟨n,run⟩ := GeneratorTM2.run M (sites c) support hmem hreach
  have he : SM.faithful (cfg M (sites c) x).stack (inputTapes w) := fun i =>
    SM.display_loaded ((stored w) i)
  obtain ⟨T',hf,bottom,physical⟩ := simulateWithBottom run (inputTapes w) he
  have hT : T' = generated w out := by
    funext i
    have pos := bottom i
    have view := hf i
    cases e : T' i with
    | mk p v =>
      rw [e] at pos view
      change p + ((stored out i).length : ℤ) = 0 + ((stored w i).length : ℤ) at pos
      simp only [generated,TM.Tape.mk.injEq]
      exact ⟨by omega,view⟩
  subst T'
  have done : SM.advance (compile M (sites c)) (cfg M (sites c) y) = none :=
    GeneratorTM2.halt M (sites c) _ _
  refine ⟨2*n,physical,SM.simulate_halt done hf,?_⟩
  have space := visitsAtMost_of_common_fence (m := rule c) (init := initial c w)
    (steps := 2*n) (lo := -(2*n : ℕ)) (hi := (2*n : ℕ)) (by
      intro u hu z h i
      obtain ⟨h₁,h₂⟩ := head_excursion h i
      change (0:ℤ) - u ≤ _ at h₁
      change _ ≤ (0:ℤ) + u at h₂
      omega)
  have card : Fintype.card K' = 4 := by decide
  convert space using 1
  all_goals try with_reducible_and_instances rfl
  rw [card]
  omega

end Generator

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorROMDigits
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading the little-endian numerals emitted by the Mathlib TM2 generator -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorROM
open Turing.PartrecToTM2

private theorem digitsValue_pos (p : PosNum) : digitsValue (trPosNum p) = (p:ℕ) := by
  induction p with
  | one => rfl
  | bit0 p ih => simp [trPosNum, digitsValue, ih, PosNum.cast_bit0]; omega
  | bit1 p ih => simp [trPosNum, digitsValue, ih, PosNum.cast_bit1]; omega

theorem digitsValue_nat (n : ℕ) : digitsValue (trNat n) = n := by
  have aux (u : Num) : digitsValue (trNum u) = (u:ℕ) := by
    cases u with
    | zero => rfl
    | pos p => exact digitsValue_pos p
  simpa [trNat] using aux (n:Num)

theorem digits_only (n : ℕ) : ∀ g ∈ trNat n, g = Γ'.bit0 ∨ g = .bit1 := by
  have pos (p : PosNum) : ∀ g ∈ trPosNum p, g = Γ'.bit0 ∨ g = .bit1 := by
    induction p with
    | one => simp [trPosNum]
    | bit0 p ih => simpa [trPosNum] using ih
    | bit1 p ih => simpa [trPosNum] using ih
  unfold trNat
  cases (n:Num) with
  | zero => simp [trNum]
  | pos p => exact pos p

end GeneratorROM

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterReset
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.CommonAlphabet.Align.side_step _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Exact erase-and-rewind trace on a marked visited interval. Static tracks
(such as previously installed fences) are carried unchanged. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Reset

open IntegerMultiplication IntegerMultiplication.TM

variable {A F : Type}

theorem atHead_apply {C : Type} (p : ℤ) (f : ℤ → C) (v : C) (d : Move) :
    (atHead p f).apply (v, d) =
      atHead (p + d.shift) (Function.update f p v) := by
  unfold atHead Tape.apply
  congr 1
  funext i
  simp only [Function.update_apply]
  by_cases h : i + d.shift = 0
  · simp [h, show p + d.shift + i = p by omega]
  · simp [h, show p + d.shift + i ≠ p by omega, show p + (i + d.shift) = p + d.shift + i by omega]

end Reset

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorROM
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.CommonAlphabet.Align.side_step _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite-control decoder for generated candidate ROMs

The generator's main stack emits a Mathlib `trList` of natural numbers. A fixed
two-tape transducer reads their little-endian digits and separators. Its two
finite registers keep the residue and place value modulo the alphabet size.
Each separator writes one literal target letter. A final backwards scan puts the
output head at zero. The source tape is read-only and may begin at any address.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorROM
open IntegerMultiplication TM Turing.PartrecToTM2
open scoped Fin.NatCast Fin.CommRing

variable {C D : Type} {M : ℕ}

private theorem head_reads {read : D → Option Γ'} {f : ℤ → D} {p s} {g : Γ'}
    (h : Reads read f p (g::s)) : read (f p) = some g := by simpa using h 0

private theorem tail_reads {read : D → Option Γ'} {f : ℤ → D} {p s} {g : Γ'}
    (h : Reads read f p (g::s)) : Reads read f (p+1) s := by
  intro i
  simpa [Int.add_assoc,Int.add_comm 1] using h (i+1)

private theorem append_contents (blank v : D) (xs : List D) :
    Function.update (contents blank xs) (xs.length:ℤ) v = contents blank (xs ++ [v]) := by
  funext k
  cases k with
  | negSucc n => simp [Function.update,contents,Tape.loaded]
  | ofNat i =>
    by_cases e : i = xs.length
    · subst i
      simp [contents,Tape.loaded]
    · by_cases hl : i < xs.length
      · simp [Function.update, e,contents,Tape.loaded, List.getElem?_append_left hl]
      · have hge : xs.length + 1 ≤ i := by omega
        simp [Function.update,e,contents,Tape.loaded, List.getElem?_eq_none (by omega : xs.length ≤ i),
          List.getElem?_eq_none (show (xs++[v]).length ≤ i by simpa using hge)]

private theorem unchanged {X : Type} (f : ℤ → X) (p : ℤ) (m : Move) :
    (Reset.atHead p f).apply (f p,m) = Reset.atHead (p+m.shift) f := by
  rw [Reset.atHead_apply, Function.update_eq_self]

section
variable [DecidableEq D] (enum : C ≃ Fin (M+1)) (read : D → Option Γ') (out : C → D) (blank : D)
local notation "δ" => advance (rule enum read out blank)

private theorem advance_at {q q' : Control M} {p u : ℤ} {xs ys : List D} {f : ℤ → D}
    {m n : Move} {v : D}
    (h : rule enum read out blank q (fun i => if i then contents blank xs u else f p) =
      issue q' (f p) v m n)
    (w : (Reset.atHead u (contents blank xs)).apply (v,n) =
      Reset.atHead (u+n.shift) (contents blank ys)) :
    δ (config q f p blank xs u) = some (config q' f (p+m.shift) blank ys (u+n.shift)) := by
  unfold advance
  have hv : (fun i => ((config q f p blank xs u).tape i).view 0) =
      (fun i => if i then contents blank xs u else f p) := by
    funext i; cases i <;> simp [config, Reset.atHead]
  change Option.map _ (rule enum read out blank q _) = _
  rw [hv, h]
  change some (Config.mk q' _) = some (Config.mk q' _)
  apply congrArg (some ∘ Config.mk q')
  funext i
  cases i
  · exact unchanged _ _ _
  · exact w

private theorem digit {p u : ℤ} {xs : List D} {f : ℤ → D} (s w : Fin (M+1))
    (g : Γ') (hg : g=.bit0 ∨ g=.bit1) (h : read (f p) = some g) :
    δ (config (scan s w) f p blank xs u) =
      some (config (scan (s + if g=.bit1 then w else 0) (w+w)) f (p+1) blank xs u) := by
  obtain rfl | rfl := hg
  case inl =>
    have ht := advance_at enum read out blank (m := .right) (n := .stay) (xs := xs) (f := f)
      (u := u) (p := p) (q := scan s w) (q' := scan s (w+w)) (by simp [rule,h])
      (unchanged (contents blank xs) u .stay)
    simpa [Move.shift] using ht
  case inr =>
    have ht := advance_at enum read out blank (m := .right) (n := .stay) (xs := xs) (f := f)
      (u := u) (p := p) (q := scan s w) (q' := scan (s+w) (w+w)) (by simp [rule,h]) (unchanged (contents blank xs) u .stay)
    simpa [Move.shift] using ht

private theorem scan_digits (gs tail : List Γ') (f : ℤ → D) (p u : ℤ) (xs : List D)
    (s w : Fin (M+1)) (valid : ∀ g ∈ gs, g=.bit0 ∨ g=.bit1)
    (h : Reads read f p (gs++tail)) :
    ∃ w', Trace δ (config (scan s w) f p blank xs u) gs.length
      (config (scan (s+w*(Nat.cast (R := Fin (M+1)) (digitsValue gs))) w') f (p+gs.length) blank xs u) ∧
      Reads read f (p+gs.length) tail := by
  induction gs generalizing s w p with
  | nil => exact ⟨w,by simpa [digitsValue] using Trace.nil (step := δ) (config (scan s w) f p blank xs u),
                    by simpa using h⟩
  | cons g gs ih =>
    have hd := digit enum read out blank (p := p) (u := u) (xs := xs) s w g
      (valid g (by simp)) (head_reads h)
    obtain ⟨w',hr,ht⟩ := ih (p+1) _ (w+w) (fun z hz => valid z (by simp [hz])) (tail_reads h)
    have tr := Trace.cons hd hr
    have off : p+1+gs.length = p+((g::gs).length:ℤ) := by simp; omega
    rw [off] at tr ht
    refine ⟨w',?_,ht⟩
    rw [show (g::gs).length = 1+gs.length by simp [Nat.add_comm]]
    convert tr using 3
    · obtain rfl | rfl := valid g (by simp) <;>
        simp [digitsValue,mul_add,add_mul,two_mul]
      all_goals abel
    · simp [Nat.add_comm]

private theorem emit (c : C) (s : List Γ') (f : ℤ → D) (p : ℤ) (xs : List D)
    (w : Fin (M+1)) (h : Reads read f p (.cons::s)) :
    δ (config (scan (enum c) w) f p blank xs xs.length) =
      some (config (scan 0 1) f (p+1) blank (xs++[out c]) (xs.length+1)) := by
  apply advance_at enum read out blank (m := .right) (n := .right) (v := out c)
  · simp [rule,head_reads h]
  · rw [Reset.atHead_apply,append_contents]

private theorem scan_list (v : List C) (xs : List D) (f : ℤ → D) (p : ℤ)
    (h : Reads read f p (trList (v.map (fun c => (enum c).val)))) :
    Trace δ (config (scan 0 1) f p blank xs xs.length)
      (trList (v.map (fun c => (enum c).val))).length
      (config (scan 0 1) f (p+(trList (v.map (fun c => (enum c).val))).length)
        blank (xs++v.map out) (xs++v.map out).length) ∧
    read (f (p+(trList (v.map (fun c => (enum c).val))).length)) = none := by
  induction v generalizing xs p with
  | nil => exact ⟨by simpa using Trace.nil (step := δ) (config (scan 0 1) f p blank xs xs.length),
                  by simpa using h 0⟩
  | cons c v ih =>
    let gs := trNat (enum c).val
    let tail := trList (v.map (fun e => (enum e).val))
    obtain ⟨w,hr,ht⟩ := scan_digits enum read out blank gs (.cons::tail) f p xs.length xs 0 1
      (digits_only _) h
    have hh : ((0:Fin (M+1)) + 1*(Nat.cast (R := Fin (M+1)) (digitsValue gs))) = enum c := by
      simp [gs,digitsValue_nat]
    rw [hh] at hr
    have sep := emit enum read out blank c tail f (p+gs.length) xs w ht
    obtain ⟨suffix,ended⟩ := ih (xs++[out c]) (p+gs.length+1) (tail_reads ht)
    rw [show (xs++[out c]).length = xs.length+1 by simp, Nat.cast_add, Nat.cast_one] at suffix
    have tr := (hr.trans (.single sep)).trans suffix
    have pos : p+gs.length+1+tail.length = p+(gs++Γ'.cons::tail).length := by simp; omega
    change read (f (p+gs.length+1+tail.length))=none at ended
    rw [pos] at ended
    refine ⟨?_,ended⟩
    change Trace δ _ (gs++Γ'.cons::tail).length
      (config _ f (p+(gs++Γ'.cons::tail).length) blank _ _)
    simpa [gs,tail, List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,
      Int.add_assoc,Int.add_comm,Int.add_left_comm] using tr

private theorem rewind (w : List D) (nw : ∀ d ∈ w, d ≠ blank) (f : ℤ → D) (p : ℤ)
    (k : ℕ) (hk : k ≤ w.length) :
    Trace δ (config returning f p blank w ((k:ℤ)-1)) (k+1)
      (config done f p blank w 0) := by
  induction k with
  | zero =>
    have hy := advance_at enum read out blank (m := .stay) (n := .right)
      (q := returning) (q' := done) (f := f) (p := p) (xs := w) (u := -1)
      (by simp [rule,show contents blank w (-1) = blank from rfl]) (unchanged (contents blank w) (-1) .right)
    exact Trace.single (by simpa [Move.shift,sub_eq_add_neg] using hy)
  | succ k ih =>
    have hlt : k < w.length := hk
    have hn : contents blank w k ≠ blank := by
      simpa [contents,Tape.loaded,List.getElem?_eq_getElem hlt] using nw w[k] (List.getElem_mem hlt)
    have hy := advance_at enum read out blank (m := .stay) (n := .left)
      (q := returning) (q' := returning) (f := f) (p := p) (xs := w) (u := (k:ℤ))
      (by simp [rule,hn]) (unchanged (contents blank w) k .left)
    have hr := ih (by omega)
    have st : δ (config returning f p blank w (k:ℤ)) = some (config returning f p blank w ((k:ℤ)-1)) :=
      by simpa [Move.shift,sub_eq_add_neg] using hy
    simpa [Nat.add_comm 1] using Trace.cons st hr

/-- The stream decoder writes the complete finite ROM starting at absolute address
zero. All token parsing, delimiter tests, rewinding and termination are charged. -/
theorem decode (v : List C) (f : ℤ → D) (p : ℤ) (hout : ∀ c, out c ≠ blank)
    (h : Reads read f p (trList (v.map (encoded enum)))) :
    let tokens := trList (v.map (encoded enum))
    let xs := v.map out
    let start := config (scan 0 1) f p blank [] 0
    let finish := config done f (p+tokens.length) blank xs 0
    Trace δ start (tokens.length + xs.length + 2) finish ∧ δ finish = none ∧
      finish.tape true = Tape.loaded blank xs := by
  let tokens := trList (v.map (encoded enum))
  let xs := v.map out
  let pend := p + tokens.length
  obtain ⟨hscan,hend⟩ := scan_list enum read out blank v [] f p h
  change read (f pend)=none at hend
  have scan' : Trace δ (config (scan 0 1) f p blank [] 0) tokens.length
      (config (scan 0 1) f pend blank xs xs.length) := by simpa [tokens,pend,xs,encoded] using hscan
  have h₁ := advance_at enum read out blank (m := .stay) (n := .left) (q := scan 0 1)
    (q' := returning) (p := pend) (f := f) (xs := xs) (u := (xs.length:ℤ))
    (by simp [rule,hend]) (unchanged (contents blank xs) _ .left)
  have turn : δ (config (scan 0 1) f pend blank xs xs.length) =
    some (config returning f pend blank xs ((xs.length:ℤ)-1)) := by simpa [Move.shift,sub_eq_add_neg] using h₁
  have nw : ∀ x ∈ xs, x ≠ blank := by
    intro x hx
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hx
    exact hout _
  have allSteps := (scan'.trans (Trace.single turn)).trans
    (rewind enum read out blank xs nw f pend xs.length le_rfl)
  refine ⟨?_,rfl,?_⟩
  · change Trace δ _ (tokens.length+xs.length+2) (config done f pend blank xs 0)
    convert allSteps using 1
    all_goals try with_reducible_and_instances rfl
    omega
  · change Reset.atHead 0 (contents blank xs) = Tape.loaded blank xs
    simp only [Reset.atHead,contents,Tape.loaded,zero_add]

end
end GeneratorROM

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorROMPipeline
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.pc_size _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Common tape layout for generation, ROM decoding and interpretation

The generator's alphabet has four nonblank symbols. Its dedicated tapes can
use four existing ROM tags to store them. Consequently generation, decoding,
table duplication and interpretation all use one finite physical alphabet.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorPipeline
open IntegerMultiplication TM Turing Turing.ToPartrec Turing.PartrecToTM2 Universal
variable {A I : Type} {M : ℕ}

private theorem mapApply {B D : Type} (f : B → D) (t : Tape B) (b : B) (m : Move) :
    (mapTape f t).apply (f b,m) = mapTape f (t.apply (b,m)) := by
  simp only [mapTape,Tape.apply,Tape.mk.injEq,true_and]
  funext i; split <;> rfl

theorem alphabetAdvance {B D Q J : Type} (f : B → D) (g : D → B)
    (fg : Function.LeftInverse g f) (r : Rule B Q J) (c : Config B Q J) :
    advance (alphabetRule f g r) (mapConfig f c) = (advance r c).map (mapConfig f) := by
  have inv (x) : g (f x) = x := fg x
  simp only [alphabetRule,advance,mapConfig,mapTape,Function.comp_def,inv,Option.map_map]
  cases h : r c.pc (fun i => (c.tape i).view 0) with
  | none => rfl
  | some a =>
    rcases a with ⟨q,op⟩
    simp only [Option.map_some,Option.some.injEq,Config.mk.injEq,true_and]
    funext i
    exact mapApply f (c.tape i) _ _

theorem alphabetTrace {B D Q J : Type} (f : B → D) (g : D → B)
    (fg : Function.LeftInverse g f) (r : Rule B Q J) {c z : Config B Q J} {n : ℕ}
    (h : Trace (advance r) c n z) :
    Trace (advance (alphabetRule f g r)) (mapConfig f c) n (mapConfig f z) := by
  induction h with
  | nil => exact .nil _
  | cons a _ ih => exact .cons (by rw [alphabetAdvance _ _ fg, a]; rfl) ih

noncomputable section
open scoped Classical

private theorem fill {B J K : Type} (e : J ↪ K) {small : J → B} {big : K → B}
    (h : ∀ j, small j = big (e j)) : CommonTapes.extend e small big = big := by
  funext k
  by_cases atIndex : ∃ j, e j = k
  · obtain ⟨j,rfl⟩ := atIndex
    simpa using h j
  · exact CommonTapes.extend_off e _ _ k atIndex

private theorem sourceReads (blank : A) (w out : List ℕ) :
    let T := sourceTape (I := I) blank w out
    GeneratorROM.Reads token T.absolute T.pos (trList out) := by
  dsimp only
  intro i
  change token (source (I := I) blank (SM.display (trList out) ((_ + ↑i) - _))) = _
  rw [token_source,add_sub_cancel_left]
  rfl

private theorem atHead_absolute {B : Type} (T : Tape B) : Reset.atHead T.pos T.absolute = T := by
  cases T
  simp [Reset.atHead,Tape.absolute]

private theorem gen_other {B : Type} (s : K' → B) (other : Index I → B) (j : Universal.Index I) :
    CommonTapes.extend generatorIndex s other (.inr j) = other (.inr j) :=
  CommonTapes.extend_off _ _ _ _ (by rintro ⟨k,h⟩; contradiction)

private theorem dec_data {B : Type} (s : Bool → B) (other : Index I → B) (i : I) :
    CommonTapes.extend decoderIndex s other (.inr (.inl i)) = other (.inr (.inl i)) :=
  CommonTapes.extend_off _ _ _ _ (by rintro ⟨b,h⟩; cases b <;> cases h)

private theorem dec_idle {B : Type} (s : Bool → B) (other : Index I → B) :
    CommonTapes.extend decoderIndex s other (.inr (.inr true)) = other (.inr (.inr true)) :=
  CommonTapes.extend_off _ _ _ _ (by rintro ⟨b,h⟩; cases b <;> cases h)

/-- Generation and decoding share the main generator tape. The computed words
and auxiliary positions depend only on the generator input. Candidate data
stay frozen, with the generated program in the loader's exact input layout. -/
theorem prepare_run (blank : A) (c : Code) (enum : Tag A I ≃ Fin (M+1)) (w : List ℕ)
    (v : List (Tag A I)) (hcode : symbolWord enum v ∈ c.eval w) :
    ∃ g, ∀ d : I → Tape A, ∃ finish,
      Trace (advance (prepare blank c enum))
        ⟨.inl (Generator.initial c []).pc,inputTapes blank w d⟩ g finish ∧
      advance (prepare blank c enum) finish = none ∧
      ∀ j, finish.tape (loaderIndex j) = (Loader.initial blank v d).tape j := by
  let out := symbolWord enum v
  let T := sourceTape (I := I) blank w out
  obtain ⟨t,gen,halt,_⟩ := Generator.code_execution c w out hcode
  obtain ⟨readROM,haltROM,rom⟩ := GeneratorROM.decode enum token Sum.inr (.inl blank)
    v T.absolute T.pos (fun _ => by simp) (sourceReads blank w out)
  refine ⟨t+1+parseTime enum v,?_⟩
  intro d
  let initialBank := inputTapes blank w d
  let genMap := mapConfig (Q := GenControl c) (J := K') (source (I := I) blank)
  let other := initialBank
  let genStart := CommonTapes.config generatorIndex other (genMap (Generator.initial c w))
  let genFinish := CommonTapes.config generatorIndex other (genMap (Generator.finalCfg c w out))
  have rg : Trace (advance (generate blank c)) genStart t genFinish :=
    CommonTapes.trace _ _ _ (alphabetTrace _ token (token_source blank) _ gen)
  have hg : advance (generate blank c) genFinish = none := by
    unfold generate
    rw [CommonTapes.advance_config,alphabetAdvance _ _ (token_source blank),halt]
    rfl
  let smallStart := GeneratorROM.config (decoderEntry M) T.absolute T.pos (.inl blank) [] 0
  let smallFinish := GeneratorROM.config (.inr true : GeneratorROM.Control M) T.absolute
    (T.pos + (trList out).length) (.inl blank) (v.map Sum.inr) 0
  let parseRule := GeneratorROM.rule enum token Sum.inr (.inl blank)
  have rp₀ : Trace (advance parseRule) smallStart (parseTime enum v) smallFinish := by
    simpa only [List.length_map,smallStart,smallFinish,parseRule,parseTime,decoderEntry,out,
      symbolWord,GeneratorROM.encoded] using readROM
  have hp₀ : advance parseRule smallFinish = none := haltROM
  let decStart := CommonTapes.config decoderIndex genFinish.tape smallStart
  let decFinish := CommonTapes.config decoderIndex genFinish.tape smallFinish
  have rp : Trace (advance (parse blank enum)) decStart (parseTime enum v) decFinish :=
    CommonTapes.trace _ _ _ rp₀
  have hp : advance (parse blank enum) decFinish = none := by
    change advance (CommonTapes.rule _ parseRule) (CommonTapes.config _ _ smallFinish) = none
    rw [CommonTapes.advance_config,hp₀]; rfl
  have boundary : decStart = ⟨decoderEntry M,genFinish.tape⟩ := by
    apply congrArg (Config.mk (decoderEntry M))
    apply fill
    intro b
    cases b with
    | false =>
      change Reset.atHead T.pos T.absolute = CommonTapes.extend generatorIndex _ _ (generatorIndex .main)
      rw [CommonTapes.extend_apply,atHead_absolute]
      rfl
    | true =>
      change Reset.atHead 0 (GeneratorROM.contents _ []) = CommonTapes.extend generatorIndex _ _ (.inr _)
      rw [gen_other]
      rfl
  rw [boundary] at rp
  obtain ⟨total,stopped⟩ := TapeSequence.run _ _ _ rg hg rp hp
  refine ⟨_,?_,stopped,?_⟩
  · have hinit : genStart.tape = initialBank := fill _ (by intro i; rfl)
    have start : TapeSequence.relabel Sum.inl genStart =
        (⟨.inl (Generator.initial c []).pc,inputTapes blank w d⟩ :
        Config _ (GenControl c ⊕ GeneratorROM.Control M) _) :=
      congrArg (Config.mk _) hinit
    rwa [start] at total
  · intro j
    rcases j with i | b
    · change CommonTapes.extend decoderIndex _ _ (.inr (.inl i)) = _
      rw [dec_data]
      change CommonTapes.extend generatorIndex _ _ (.inr _) = _
      rw [gen_other]
      rfl
    · cases b with
      | false =>
        change CommonTapes.extend decoderIndex _ _ (decoderIndex true) = _
        rw [CommonTapes.extend_apply]
        rfl
      | true =>
        change CommonTapes.extend decoderIndex _ _ (.inr (.inr true)) = _
        rw [dec_idle]
        change CommonTapes.extend generatorIndex _ _ (.inr _) = _
        rw [gen_other]
        rfl

end
end GeneratorPipeline

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorInputRun
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Starting the generator and interpreter from an ordinary unary tape

The extra tape holds the scheduler's unary index at an arbitrary address.
The adapter populates the generator's main tape, then a single transition
dispatches to the fixed generation, decoding and interpretation pipeline.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorInputRun
open IntegerMultiplication TM Universal Turing.ToPartrec Turing.PartrecToTM2
open Generator (unaryInput)
open scoped Classical
noncomputable section

variable {A I : Type} {M : ℕ}

private theorem map_loaded {B D : Type} (f : B → D) (blank : B) (xs : List B) :
    GeneratorPipeline.mapTape f (Tape.loaded blank xs) = Tape.loaded (f blank) (xs.map f) := by
  simp only [GeneratorPipeline.mapTape,Tape.loaded,Tape.mk.injEq,true_and]
  funext k
  cases k with
  | negSucc _ => rfl
  | ofNat n =>
    simp only [List.getElem?_map]
    cases xs[n]? <;> rfl

private theorem main_tape (blank : A) (j : ℕ) (d : I → Tape A) :
    GeneratorPipeline.inputTapes blank (unaryInput j) d (.inl .main) =
      Tape.loaded (.inl blank) (Generator.Input.word
        (GeneratorPipeline.source blank (some .cons)) (GeneratorPipeline.source blank (some .bit1)) j) := by
  dsimp only [GeneratorPipeline.inputTapes,Generator.inputTapes,Generator.stored,K'.elim]
  rw [map_loaded,List.map_map,Generator.Input.map_trList_input]
  rfl

private theorem idle {B J K : Type} (e : J ↪ K) (s : J → B) (old new : K → B)
    (on : ∀ j, s j = new (e j)) (off : ∀ k, (¬∃ j, e j = k) → old k = new k) :
    CommonTapes.extend e s old = new := by
  funext k
  by_cases h : ∃ j,e j = k
  · obtain ⟨j,rfl⟩ := h
    simpa using on j
  · rw [CommonTapes.extend_off _ _ _ _ h]
    exact off k h

private theorem pipeline_bank {B : Type} (source : Tape B) (bank : GeneratorPipeline.Index I → Tape B)
    (old : Index I → Tape B) (hc : old (.inl ()) = source) :
    CommonTapes.extend pipelineIndex bank old = Sum.elim (fun _ => source) bank := by
  apply idle
  · intro _; rfl
  · intro i h
    rcases i with _ | i
    · exact hc
    · exact (h ⟨i,rfl⟩).elim

/-- The finite unary adapter reaches the encoded generator input and returns the unary head. -/
theorem copy_phase [Fintype I] (blank : A) (mark : Letter A I) (distinct : Sum.inl blank ≠ mark)
    (c : Code) (H : ℤ) (j : ℕ) (d : I → Tape A) :
    let old := unaryTapes blank mark H j d
    let g := GeneratorPipeline.initial (M := M) blank c (unaryInput j) d
    ∃ f, Trace (advance (copyRule blank mark)) ⟨.copy,old⟩ (2*j+4) f ∧
      advance (copyRule blank mark) f = none ∧
      VisitsAtMost (copyRule blank mark) ⟨.copy,old⟩ (2*j+4) (8*j+18+Fintype.card (Index I)) ∧
      CommonTapes.config pipelineIndex old g = ⟨g.pc,f.tape⟩ := by
  let b : Letter A I := .inl blank
  let cons : Letter A I := GeneratorPipeline.source blank (some .cons)
  let one : Letter A I := GeneratorPipeline.source blank (some .bit1)
  let src := Generator.Input.source b mark H j
  let a := Generator.Input.pair .copy src (Tape.loaded b [])
  let f := Generator.Input.pair .done src (Tape.loaded b (Generator.Input.word cons one j))
  let pre := Generator.Input.rule mark cons one
  let old := unaryTapes blank mark H j d
  let aa := CommonTapes.config copyIndex old a
  let ff := CommonTapes.config copyIndex old f
  let g := GeneratorPipeline.initial (M := M) blank c (unaryInput j) d
  let gg := CommonTapes.config pipelineIndex old g
  have s₁ : Trace (advance (copyRule blank mark)) aa (2*j+4) ff :=
    CommonTapes.trace _ pre _ (Generator.Input.run b mark cons one H j distinct)
  have h₁ : advance (copyRule blank mark) ff = none := by
    change advance (CommonTapes.rule _ pre) (CommonTapes.config _ _ f) = _
    rw [CommonTapes.advance_config,Generator.Input.halted]; rfl
  have v₁ := CommonTapes.visits copyIndex pre old a _ _ (Generator.Input.space b mark cons one H j)
  have ca : aa.tape = old := by
    apply idle
    · intro i
      cases i with
      | false => rfl
      | true =>
        change Tape.loaded b [] = GeneratorPipeline.mapTape _ (Tape.loaded none [])
        rw [map_loaded]; rfl
    · intro _ _; rfl
  have cf : ff.tape = Sum.elim (fun _ => src) g.tape := by
    apply idle
    · intro i
      cases i with
      | false => rfl
      | true => exact (main_tape blank j d).symm
    · intro i h
      rcases i with _ | k
      · rfl
      · rcases k with k | k
        · cases k with
          | main => exact (h ⟨true,rfl⟩).elim
          | rev | aux | stack => rfl
        · cases k <;> rfl
  have cg : gg.tape = Sum.elim (fun _ => src) g.tape := pipeline_bank src _ old rfl
  have eqg : gg = ⟨g.pc,ff.tape⟩ := by exact congrArg (Config.mk g.pc) (cg.trans cf.symm)
  have ea : aa = ⟨.copy,old⟩ := congrArg (Config.mk _) ca
  change VisitsAtMost (copyRule blank mark) aa _ _ at v₁
  rw [ea] at s₁ v₁
  exact ⟨ff,s₁,h₁,v₁,eqg⟩

/-- Every finite prefix of the generator and interpreter runs after the unary adapter. -/
theorem run_prefix [Finite A] [Fintype I] (blank : A) (mark : Letter A I)
    (distinct : Sum.inl blank ≠ mark) (c : Code) (enum : Tag A I ≃ Fin (M+1))
    (H : ℤ) (j : ℕ) (d : I → Tape A)
    {z : Config (Letter A I) (GeneratorPipeline.Control c M) (GeneratorPipeline.Index I)} {t : ℕ}
    (tr : Trace (advance (GeneratorPipeline.rule blank c enum))
      (GeneratorPipeline.initial blank c (unaryInput j) d) t z) :
    Trace (advance (rule blank mark c enum)) (initial blank mark c H j d)
      (2*j+5+t) (finalCfg blank mark H j z) := by
  let old := unaryTapes blank mark H j d
  let zz := CommonTapes.config pipelineIndex old z
  obtain ⟨f,first,stop,_,eqg⟩ := copy_phase (M := M) blank mark distinct c H j d
  have second := CommonTapes.trace pipelineIndex (GeneratorPipeline.rule blank c enum) old tr
  rw [eqg] at second
  have allSteps := ((TapeSequence.first_trace _ (pipelineRule blank c enum) _ first).trans
    (.single (TapeSequence.handoff _ _ _ stop))).trans
    (TapeSequence.second_trace _ _ _ second)
  let src := Generator.Input.source (.inl blank) mark H j
  have cz : zz.tape = Sum.elim (fun _ => src) z.tape := pipeline_bank src _ old rfl
  have ez : TapeSequence.relabel (T := Control c M) Sum.inr zz =
      finalCfg blank mark H j z := congrArg (Config.mk _) cz
  rw [← ez]
  exact allSteps

/-- Any halting pipeline computation from the encoded input runs on the same
hardware from ordinary unary marks. Its time gains exactly the adapter and
one dispatch. The extra tape returns to its initial head and contents. -/
theorem run [Finite A] [Fintype I] (blank : A) (mark : Letter A I)
    (distinct : Sum.inl blank ≠ mark) (c : Code) (enum : Tag A I ≃ Fin (M+1))
    (H : ℤ) (j : ℕ) (d : I → Tape A)
    {z : Config (Letter A I) (GeneratorPipeline.Control c M) (GeneratorPipeline.Index I)} {t S : ℕ}
    (tr : Trace (advance (GeneratorPipeline.rule blank c enum))
      (GeneratorPipeline.initial blank c (unaryInput j) d) t z)
    (halt : advance (GeneratorPipeline.rule blank c enum) z = none)
    (vis : VisitsAtMost (GeneratorPipeline.rule blank c enum)
      (GeneratorPipeline.initial blank c (unaryInput j) d) t S) :
    let m := rule blank mark c enum
    let x := initial blank mark c H j d
    let y := finalCfg blank mark H j z
    Trace (advance m) x (2*j+5+t) y ∧ advance m y = none ∧
      VisitsAtMost m x (2*j+5+t) (8*j+18 + S + 2*(Fintype.card I+7)) := by
  let src := Generator.Input.source (.inl blank) mark H j
  let old := unaryTapes blank mark H j d
  let g := GeneratorPipeline.initial (M := M) blank c (unaryInput j) d
  let gg := CommonTapes.config pipelineIndex old g
  let zz := CommonTapes.config pipelineIndex old z
  let pipeline := GeneratorPipeline.rule blank c enum
  obtain ⟨ff,s₁,h₁,v₁,eqg⟩ := copy_phase (M := M) blank mark distinct c H j d
  have s₂ := CommonTapes.trace pipelineIndex pipeline old tr
  have h₂ : advance (pipelineRule blank c enum) zz = none := by
    change advance (CommonTapes.rule _ pipeline) (CommonTapes.config _ _ z) = _
    rw [CommonTapes.advance_config,halt]; rfl
  have v₂ := CommonTapes.visits pipelineIndex pipeline old g _ _ vis
  have cz : zz.tape = Sum.elim (fun _ => src) z.tape := pipeline_bank src _ old rfl
  change Trace (advance (pipelineRule blank c enum)) gg t zz at s₂
  change VisitsAtMost (pipelineRule blank c enum) gg t _ at v₂
  change gg = _ at eqg
  rw [eqg] at s₂ v₂
  obtain ⟨allSteps,stops⟩ := TapeSequence.run _ _ _ s₁ h₁ s₂ h₂
  have bound := TapeSequence.visitsAtMost _ _ _ s₁ h₁ s₂ v₁ v₂
  have ez : TapeSequence.relabel (T := Control c M) Sum.inr zz =
      finalCfg blank mark H j z := congrArg (Config.mk _) cz
  rw [ez] at allSteps
  rw [ez] at stops
  refine ⟨allSteps,stops,?_⟩
  have count : Fintype.card (Index I) = Fintype.card I + 7 := by
    have four : Fintype.card K' = 4 := by decide
    simp [Index,GeneratorPipeline.Index,Universal.Index,four,Fintype.card_sum]
    omega
  rw [count] at bound
  convert bound using 1 <;> first | rfl | omega

end
end GeneratorInputRun

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorROMExecute
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.pc_size _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform generation and interpretation of finite transition tables -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorPipeline
open IntegerMultiplication TM Turing Turing.ToPartrec Turing.PartrecToTM2 Universal
variable {A Q I : Type} {M N : ℕ}

theorem finite_control (c : Code) (m : ℕ) : Finite (Control c m) := by
  have := Generator.finite_physical_control c
  infer_instance

private theorem elapsed_space {B R J : Type} [Fintype J] (r : Rule B R J)
    (x : Config B R J) (g : ℕ) : VisitsAtMost r x g (Fintype.card J * (2*g+1)) := by
  have slow := visitsAtMost_of_tape_fences (m := r) (init := x) (steps := g)
    (fun i => (x.tape i).pos-g) (fun i => (x.tape i).pos+g)
    (by intro u h z run i; have e := head_excursion run i; omega)
  have hw (i : J) : ((x.tape i).pos + g + 1 - ((x.tape i).pos-g)).toNat = 2*g+1 := by omega
  simpa [hw] using slow

/-- One fixed finite rule generates a ROM on its input index, installs it and
runs the candidate. For this particular index the time and space overhead
constants are independent of the candidate input, runtime and visited cells. -/
theorem run_numbered_sharp [Finite A] [Fintype I] (blank : A) (c : Code) (enum : Tag A I ≃ Fin (M+1))
    (w : List ℕ) (states : Q ≃ Fin N) (entry : Q) (candidate : Rule A Q I)
    (reads : List (I → A)) (complete : ∀ r, r ∈ reads)
    (hcode : symbolWord enum (Reindex.encode states entry candidate reads) ∈ c.eval w) :
    ∃ E : ℕ, 0 < E ∧ ∀ (d : I → Tape A) {z : Config A Q I} {t S : ℕ},
      Trace (advance candidate) ⟨entry,d⟩ t z → advance candidate z = none →
      VisitsAtMost candidate ⟨entry,d⟩ t S →
      ∃ n finish, n ≤ E*(t+1) ∧
        Trace (advance (rule blank c enum)) (initial blank c w d) n finish ∧
        advance (rule blank c enum) finish = none ∧
        (∀ i, finish.tape (.inr (.inl i)) = dataCell (z.tape i)) ∧
        VisitsAtMost (rule blank c enum) (initial blank c w d) n (S+E) := by
  classical
  let v := Reindex.encode states entry candidate reads
  let K := 4*(v.length+1)
  obtain ⟨g,prefixRun⟩ := prepare_run blank c enum w v hcode
  let J := Fintype.card (Index I)
  let pre := J*(2*g+1)
  let U := g+1+2*v.length+3
  let V := pre + Fintype.card I + 2*(v.length+1) + 2*(v.length+2*K+1) + J
  let E := U + K + V + 1
  refine ⟨E,by dsimp [E]; omega,?_⟩
  intro d z t S candidateRun candidateHalt candidateSpace
  obtain ⟨a,ra,ha,layout⟩ := prefixRun d
  obtain ⟨s,b,ht,hb,endB,dataB,spaceB⟩ := Reindex.install_numbered_sharp states entry blank
    candidate reads complete d candidateRun candidateHalt candidateSpace
  let first := prepare blank c enum
  let firstStart : Config _ (GenControl c ⊕ GeneratorROM.Control M) _ :=
    ⟨.inl (Generator.initial c []).pc,inputTapes blank w d⟩
  let boot : Config (Letter A I) (Loader.Control ⊕ PC) (Universal.Index I) := TapeSequence.relabel Sum.inl (Loader.initial blank v d)
  let onBank := CommonTapes.config loaderIndex a.tape (Q := Loader.Control ⊕ PC)
  have layout' : onBank boot = ⟨.inl .copy,a.tape⟩ := by
    apply congrArg (Config.mk _)
    funext j
    cases j with
    | inl k =>
      exact CommonTapes.extend_off _ _ _ _ (by rintro ⟨j,h⟩; contradiction)
    | inr j =>
      change CommonTapes.extend loaderIndex _ _ (loaderIndex j) = _
      rw [CommonTapes.extend_apply]
      exact (layout j).symm
  have second : Trace (advance (execute blank)) (onBank boot) s (onBank b) :=
    CommonTapes.trace _ _ _ hb
  have halted : advance (execute blank) (onBank b) = none := by
    unfold execute
    rw [CommonTapes.advance_config,endB]; rfl
  have cover := CommonTapes.visits loaderIndex (Loader.installAndRun blank) a.tape boot s _ spaceB
  rw [layout'] at second
  change VisitsAtMost (execute blank) (onBank boot) s _ at cover
  rw [layout'] at cover
  obtain ⟨allSteps,done⟩ := TapeSequence.run _ _ _ ra ha second halted
  have allSpace := TapeSequence.visitsAtMost _ _ _ ra ha second (elapsed_space first firstStart g) cover
  refine ⟨_,_,?_,allSteps,done,?_,?_⟩
  · calc
      g+1+s ≤ U + K*(t+1) := by dsimp [U,K,v]; omega
      _ ≤ (U+K)*(t+1) := by nlinarith
      _ ≤ E*(t+1) := Nat.mul_le_mul_right _ (by dsimp [E]; omega)
  · intro i
    change CommonTapes.extend loaderIndex _ _ (loaderIndex (.inl i)) = _
    rw [CommonTapes.extend_apply]
    exact dataB i
  · obtain ⟨cells,count,contains⟩ := allSpace
    refine ⟨cells,count.trans ?_,contains⟩
    change pre + (Fintype.card I + 2*(v.length+1) +
        (S + 2*(v.length+2*K+1)) + J) ≤ S+E
    dsimp [E,V]
    omega

end GeneratorPipeline

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorForever
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Divergence through unary input, code generation and ROM dispatch -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorPipeline
open IntegerMultiplication TM Turing Turing.ToPartrec Turing.PartrecToTM2 Universal
variable {A I : Type} {M : ℕ}

/-- Once a total generator emits the installed program, every unbounded family of
installer prefixes lifts to an unbounded family of physical pipeline prefixes. -/
theorem runsForever_of_loader [Finite A] [Fintype I] (blank : A) (c : Code)
    (enum : Tag A I ≃ Fin (M+1)) (w : List ℕ) (v : List (Tag A I))
    (hcode : symbolWord enum v ∈ c.eval w) (d : I → Tape A)
    (live : RunsForever (Loader.installAndRun blank)
      (TapeSequence.relabel Sum.inl (Loader.initial blank v d))) :
    RunsForever (rule blank c enum) (initial blank c w d) := by
  obtain ⟨g,prepares⟩ := prepare_run blank c enum w v hcode
  obtain ⟨a,first,halt,layout⟩ := prepares d
  let boot : Config (Letter A I) (Loader.Control ⊕ PC) (Universal.Index I) :=
    TapeSequence.relabel Sum.inl (Loader.initial blank v d)
  let onBank := CommonTapes.config loaderIndex a.tape (Q := Loader.Control ⊕ PC)
  have mounted : onBank boot = ⟨.inl .copy,a.tape⟩ := by
    apply congrArg (Config.mk _)
    funext j
    cases j with
    | inl k => exact CommonTapes.extend_off _ _ _ _ (by rintro ⟨j,h⟩; contradiction)
    | inr j =>
      change CommonTapes.extend loaderIndex _ _ (loaderIndex j) = _
      rw [CommonTapes.extend_apply]
      exact (layout j).symm
  apply runsForever_of_long
  intro n
  obtain ⟨z,hz⟩ := live n
  have second : Trace (advance (execute blank)) (onBank boot) n (onBank z) :=
    CommonTapes.trace _ _ _ hz
  rw [mounted] at second
  have switched := (TapeSequence.first_trace _ (execute blank) (.inl .copy) first).trans
    (.single (TapeSequence.handoff _ _ _ halt))
  exact ⟨g+1+n,by omega,_,switched.trans (TapeSequence.second_trace _ _ _ second)⟩

end GeneratorPipeline

namespace GeneratorInputRun
open IntegerMultiplication TM Turing.ToPartrec Turing.PartrecToTM2 Universal
variable {A I : Type} {M : ℕ}

theorem runsForever_of_pipeline [Finite A] [Fintype I] (blank : A) (mark : Letter A I)
    (distinct : Sum.inl blank ≠ mark) (c : Code) (enum : Tag A I ≃ Fin (M+1))
    (H : ℤ) (j : ℕ) (d : I → Tape A)
    (live : RunsForever (GeneratorPipeline.rule blank c enum)
      (GeneratorPipeline.initial blank c (Generator.unaryInput j) d)) :
    RunsForever (rule blank mark c enum) (initial blank mark c H j d) := by
  apply runsForever_of_long
  intro n
  obtain ⟨z,tr⟩ := live n
  exact ⟨_,by omega,_,run_prefix blank mark distinct c enum H j d tr⟩

end GeneratorInputRun

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreter
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.CommonAlphabet.Align.side_step _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Space fences on simulated multitape steps

A fence attaches two read-only bits to each symbol. At an endpoint an outward move
of any head causes the whole attempted transition to abort. The aborted state is
distinguishable from an ordinary halt. The test is performed by finite control
on the symbols under the physical heads and costs one transition.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.Fence

open IntegerMultiplication TM

variable {A Q I : Type}

private theorem permits_iff {lo hi p : ℤ} (hl : lo ≤ p) (hr : p ≤ hi) (d : Move) :
    permits (bits lo hi p) d = true ↔ lo ≤ p + d.shift ∧ p + d.shift ≤ hi := by
  cases d <;> simp [permits, bits, Move.shift] <;> omega

private theorem markedTape_apply (lo hi : ℤ) (x : Tape A) (o : A × Move) :
    (markedTape lo hi x).apply ((o.1, bits lo hi x.pos), o.2) =
      markedTape lo hi (x.apply o) := by
  unfold markedTape Tape.apply
  congr 1
  funext k
  by_cases h : k + o.2.shift = 0
  · have hp : x.pos + o.2.shift + k = x.pos := by omega
    simp [h, hp]
  · have hp : x.pos + o.2.shift + k = x.pos + (k + o.2.shift) := by omega
    simp [h, hp]

private theorem stay_put {B : Type} (x : Tape B) :
    x.apply (x.view 0, Move.stay) = x := by
  cases x with
  | mk p f =>
    simp [Tape.apply, Move.shift]
    funext k
    split <;> simp_all

/-- Physical transition equation in absolute coordinates. The coordinate test
in the specification is implemented by the local two-bit guard. -/
theorem advance_marked [Fintype I] (m : Rule A Q I) (lo hi : I → ℤ)
    (x : Config A Q I) (hx : within lo hi x) :
    advance (guard m) (marked lo hi false x) =
      (advance m x).map (fun y =>
        if within lo hi y then marked lo hi false y else marked lo hi true x) := by
  cases ht : m x.pc (fun i => (x.tape i).view 0) with
  | none => simp [advance, guard, marked, markedTape, ht]
  | some qo =>
    rcases qo with ⟨q, o⟩
    let y : Config A Q I := ⟨q, fun i => (x.tape i).apply (o i)⟩
    have hcond :
        (∀ i, permits (bits (lo i) (hi i) (x.tape i).pos) (o i).2 = true) ↔
          within lo hi y :=
      forall_congr' fun i => permits_iff (hx i).1 (hx i).2 _
    change (guard m (false, x.pc) (fun i => ((x.tape i).view 0,
      bits (lo i) (hi i) ((x.tape i).pos + 0)))).map _ = _
    by_cases hy : within lo hi y
    · have hall := hcond.mpr hy
      dsimp only [y] at hy
      simp [guard, ht, advance, hall, hy]
      congr 2
      funext i
      exact markedTape_apply _ _ _ _
    · have hfail := mt hcond.mp hy
      dsimp only [y] at hy
      simp [guard, ht, advance, hfail, hy]
      congr 2
      funext i
      simpa [marked, markedTape] using stay_put (markedTape (lo i) (hi i) (x.tape i))

/-- If every prefix fits, the guard reproduces the original trace with exactly
the same number of physical transitions. -/
theorem trace_marked [Fintype I] (m : Rule A Q I) (lo hi : I → ℤ)
    {x y : Config A Q I} {n : ℕ} (h : Trace (advance m) x n y)
    (fits : ∀ {k c}, k ≤ n → Trace (advance m) x k c → within lo hi c) :
    Trace (advance (guard m)) (marked lo hi false x) n (marked lo hi false y) := by
  induction h with
  | nil => exact .nil _
  | @cons x u y n step _ ih =>
    have hx := fits (Nat.zero_le _) (.nil x)
    have hu := fits (by omega : 1 ≤ 1 + n) (Trace.single step)
    refine .cons ?_ (ih ?_)
    · simp [advance_marked m lo hi x hx, step, hu]
    · intro k c hk hkc
      exact fits (by omega) (.cons step hkc)

end Uniform.Fence

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterTrial
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The geometric scheduler's bounded trial on physical tape configurations

A tick consults the finite transition rule once. A stopped run is returned only
when the terminal control state indicates success. The returned configuration
contains the tentative output already written on tape by the candidate.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform

open IntegerMultiplication TM

variable {A Q I : Type}

/-- A successful clocked trial contains an actual halting trace. The one
additional tick consults the transition table at its endpoint. -/
theorem tapeTrial_iff (m : Rule A Q I) (accept : Q → Bool) (b : ℕ) (x y : Config A Q I) :
    Schedule.tryFor (tapeTick m accept) b x = some y ↔
      ∃ t < b, Trace (advance m) x t y ∧ advance m y = none ∧ accept y.pc = true := by
  induction b generalizing x with
  | zero => simp [Schedule.tryFor]
  | succ b ih =>
    cases step : advance m x with
    | none =>
      constructor
      · intro h
        cases hg : accept x.pc with
        | false => simp [Schedule.tryFor, tapeTick, step, hg] at h
        | true =>
          obtain rfl : x = y := by simpa [Schedule.tryFor, tapeTick, step, hg] using h
          exact ⟨0, by omega, .nil _, step, hg⟩
      · rintro ⟨t, _, run, halt, ok⟩
        cases run with
        | nil => simp [Schedule.tryFor, tapeTick, step, ok]
        | cons hs => simp [step] at hs
    | some u =>
      simp only [Schedule.tryFor, tapeTick, step, ih]
      constructor
      · rintro ⟨k, hk, hrun, hhalt, hok⟩
        exact ⟨1+k, by omega, .cons step hrun, hhalt, hok⟩
      · rintro ⟨k, hk, hrun, hhalt, hok⟩
        cases hrun with
        | nil => simp [step] at hhalt
        | @cons _ v _ j h' tail =>
          obtain rfl : v = u := Option.some.inj (h'.symm.trans step)
          exact ⟨j, by omega, tail, hhalt, hok⟩

namespace Fence

/-- Every confined run completes within one more tick than the number of its
successful physical transitions, independent of the fence width. -/
theorem trial_complete [Fintype I] (m : Rule A Q I) (lo hi : I → ℤ)
    {x y : Config A Q I} {b t : ℕ} (ht : t < b) (run : Trace (advance m) x t y)
    (halt : advance m y = none)
    (fits : ∀ {k c}, k ≤ t → Trace (advance m) x k c → within lo hi c) :
    Schedule.tryFor (tapeTick (guard m) (fun q => !q.1)) b (marked lo hi false x) =
      some (marked lo hi false y) :=
  (tapeTrial_iff _ _ _ _ _).2 ⟨t, ht, trace_marked m lo hi run fits,
    by simp [advance_marked m lo hi y (fits le_rfl run), halt], rfl⟩

end Fence

end Uniform

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSpace
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From distinct visited cells to fences for repeated attempts

Unit head movements force every intermediate address between the start and
current position to have been visited. A cardinal space bound thus gives fixed
intervals about the initial heads even when the individual visited sets differ
between attempts or input values.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform

open IntegerMultiplication TM

variable {A Q I : Type}

/-- A unit head visits every address between its initial and final positions. -/
theorem crosses {m : Rule A Q I} {x y : Config A Q I} {t : ℕ}
    (run : Trace (advance m) x t y) (i : I) (p : ℤ)
    (left : min (x.tape i).pos (y.tape i).pos ≤ p)
    (right : p ≤ max (x.tape i).pos (y.tape i).pos) :
    ∃ j ≤ t, ∃ z, Trace (advance m) x j z ∧ (z.tape i).pos = p := by
  induction run with
  | nil x => exact ⟨0, le_rfl, x, .nil _, by simpa using le_antisymm left right⟩
  | @cons x u y n step _ ih =>
    by_cases he : (x.tape i).pos = p
    · exact ⟨0,Nat.zero_le _,x,.nil _,he⟩
    · have hd := head_excursion (Trace.single step) i
      simp only [Nat.cast_one] at hd
      obtain ⟨k,hk,z,sub,hp⟩ := ih (by omega) (by omega)
      exact ⟨1+k,by omega,z,.cons step sub,hp⟩

/-- If at most `space` cells were visited, then each individual tape head
is always within that distance of its initial position. -/
theorem radius_of_visits {m : Rule A Q I} {x y : Config A Q I} {t k space : ℕ}
    (budget : VisitsAtMost m x t space) (hk : k ≤ t) (run : Trace (advance m) x k y) (i : I) :
    (x.tape i).pos - space ≤ (y.tape i).pos ∧ (y.tape i).pos ≤ (x.tape i).pos + space := by
  classical
  obtain ⟨v,hv,cover⟩ := budget
  let a := (x.tape i).pos
  let b := (y.tape i).pos
  let e := Function.Embedding.sectR i ℤ
  have hsub : (Finset.Icc (min a b) (max a b)).map e ⊆ v := by
    intro z hz
    obtain ⟨p,hp,hpz⟩ := Finset.mem_map.mp hz
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hp
    obtain ⟨j,hj,c,hc,hpos⟩ := crosses run i p hlo hhi
    subst z
    exact hpos ▸ cover j (hj.trans hk) c hc i
  have hc := (Finset.card_le_card hsub).trans hv
  rw [Finset.card_map, Int.card_Icc] at hc
  change a - space ≤ b ∧ b ≤ a + space
  omega

end Uniform

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRoundControl
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.CommonAlphabet.Align.side_step _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Physical enumeration of geometric scheduling slots

Two one-dimensional tapes have a single mark at the origin. Their head offsets
are the zero-based candidate index and the current clock exponent. Thus the
last slot of round `s` has offsets `(s-1,0)`. Transferring the index back to the
other head starts the next round without multiplying or dividing any counters.
The state `offer` is the boundary at which a caller can suspend this control
during a bounded attempt.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace RoundControl
open IntegerMultiplication

private theorem cursor_move (p : ℤ) (m : TM.Move) :
    (cursor p).apply ((cursor p).view 0, m) = cursor (p+m.shift) := by
  simp only [cursor, TM.Tape.apply, add_zero, TM.Tape.mk.injEq, true_and]
  funext d
  split
  · rw [show p + m.shift + d = p by omega]
  · rw [show p + m.shift + d = p + (d + m.shift) by omega]

private theorem step {st st' : State} {i a i' a' : ℕ} (mi ma : TM.Move)
    (hi : (i : ℤ) + mi.shift = i') (ha : (a : ℤ) + ma.shift = a')
    (h : rule st (fun j => ((cfg st i a).tape j).view 0) =
      some (st', fun j => (((cfg st i a).tape j).view 0, if j then ma else mi))) :
    TM.advance rule (cfg st i a) = some (cfg st' i' a') := by
  unfold TM.advance
  change Option.map _ (rule st _) = _
  rw [h]
  simp only [Option.map_some, Option.some.injEq]
  apply congrArg (TM.Config.mk st')
  funext j
  cases j
  · exact hi ▸ cursor_move i mi
  · exact ha ▸ cursor_move a ma

/-- Adjacent slots differ by a single simultaneous movement. -/
theorem next_slot (i a : ℕ) : TM.advance rule (cfg .offer i (a+1)) =
    some (cfg .offer (i+1) a) :=
  step .right .left (by simp [TM.Move.shift]) (by simp [TM.Move.shift])
    (by simp [rule, cfg, cursor]; omega)

theorem enter_rollover (i : ℕ) : TM.advance rule (cfg .offer i 0) =
    some (cfg .rollover i 0) := step .stay .stay (by simp [TM.Move.shift]) (by simp [TM.Move.shift])
      (by simp [rule, cfg, cursor])

theorem transfer (i a : ℕ) : TM.advance rule (cfg .rollover (i+1) a) =
    some (cfg .rollover i (a+1)) :=
  step .left .right (by simp [TM.Move.shift]) (by simp [TM.Move.shift])
    (by simp [rule, cfg, cursor]; omega)

theorem begin_round (a : ℕ) : TM.advance rule (cfg .rollover 0 a) =
    some (cfg .offer 0 (a+1)) :=
  step .stay .right (by simp [TM.Move.shift]) (by simp [TM.Move.shift])
    (by simp [rule, cfg, cursor])

end RoundControl

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleMachine
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.CommonAlphabet.Align.side_step _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Fixed physical schedule around a restartable candidate executor

The two counter heads of the schedule are exposed to the executor. The executor
can read their offsets by scanning to the origin marks. Its unsuccessful return
must restore these heads and the reusable work tapes. The combined machine delegates
each executor instruction to the same finite tape transition table, then resumes
the geometric enumeration. An accepting return halts the combined rule in place.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ScheduleMachine
open IntegerMultiplication
variable {A Q I : Type}

private theorem mapTape_apply {B C : Type} (g : B → C) (t : TM.Tape B) (op : B × TM.Move) :
    (mapTape g t).apply (g op.1,op.2) = mapTape g (t.apply op) := by
  simp only [mapTape,TM.Tape.apply,TM.Tape.mk.injEq,true_and]
  funext d
  split <;> rfl

private theorem unchanged (t : TM.Tape A) : t.apply (t.view 0,.stay) = t := by
  cases t with
  | mk p f =>
    simp only [TM.Tape.apply,TM.Move.shift,add_zero,TM.Tape.mk.injEq,true_and]
    funext d
    split <;> simp_all

section
variable [Finite A] (blank mark : A) (start : Q) (trial : TM.Rule A Q (Index I)) (accept : Q → Bool)
local notation "M" => rule blank mark start trial accept

theorem run_step {x y : TM.Config A Q (Index I)} (hx : TM.advance trial x = some y) :
    TM.advance M (enter x) = some (enter y) := by
  unfold TM.advance at *
  cases h : trial x.pc (fun j => (x.tape j).view 0) with
  | none => simp [h] at hx
  | some v =>
    rcases v with ⟨q,o⟩
    simp only [h,Option.map_some,Option.some.injEq] at hx
    subst y
    simp [enter, rule, h]

theorem run_lift {x y : TM.Config A Q (Index I)} {t : ℕ} (h : Trace (TM.advance trial) x t y) :
    Trace (TM.advance M) (enter x) t (enter y) := by
  induction h with
  | nil => exact .nil _
  | cons hs _ ih => exact .cons (run_step blank mark start trial accept hs) ih

theorem run_fenced {lo hi : Index I → ℤ} {x y : TM.Config A Q (Index I)} {t : ℕ}
    (h : FencedRun trial lo hi x t y) : FencedRun M lo hi (enter x) t (enter y) := by
  refine ⟨run_lift blank mark start trial accept h.1, ?_⟩
  intro k hk c run i
  obtain ⟨z,pre,_⟩ := trace_split h.1 hk
  have e := trace_endpoint_unique run (run_lift blank mark start trial accept pre)
  subst c
  exact h.2 k hk z pre i

theorem finish_accept {x : TM.Config A Q (Index I)} (h : TM.advance trial x = none)
    (ha : accept x.pc = true) : TM.advance M (enter x) = none := by
  unfold TM.advance at *
  have hnone : trial x.pc (fun j => (x.tape j).view 0) = none := by simpa using h
  simp [enter, rule, hnone, ha]

theorem finish_retry {x : TM.Config A Q (Index I)} (h : TM.advance trial x = none)
    (ha : accept x.pc = false) :
    TM.advance M (enter x) = some ⟨.inl .offer, x.tape⟩ := by
  unfold TM.advance at *
  have hnone : trial x.pc (fun j => (x.tape j).view 0) = none := by simpa using h
  simp only [enter, rule, hnone, ha, Bool.false_eq_true, ite_false, if_false, Option.map_some, Option.some.injEq]
  apply congrArg (TM.Config.mk (A := A) (I := Index I) (Sum.inl RoundControl.State.offer : PC Q))
  exact funext fun j => unchanged (x.tape j)

include blank mark start trial accept in
private theorem control_step (hne : blank ≠ mark) (work : I → TM.Tape A)
    {x y : TM.Config Bool RoundControl.State Bool}
    (h : TM.advance RoundControl.rule x = some y) :
    TM.advance M ⟨.inl x.pc, mount blank mark x.tape work⟩ =
      some ⟨continuation start y.pc, mount blank mark y.tape work⟩ := by
  classical
  have dec (j : Bool) : decide (((mount blank mark x.tape work (.inl j)).view 0) = mark) =
      (x.tape j).view 0 := by
    simp only [mount, mapTape, letter]
    by_cases e : (x.tape j).view 0 = true
    · simp [e]
    · simp [e, hne]
  unfold TM.advance at h ⊢
  cases hx : RoundControl.rule x.pc (fun j => (x.tape j).view 0) with
  | none => simp [hx] at h
  | some v =>
    rcases v with ⟨st,ops⟩
    simp only [hx, Option.map_some, Option.some.injEq] at h
    subst y
    simp only [rule, dec, hx, Option.map_some, Option.some.injEq]
    apply congrArg (TM.Config.mk (continuation start st))
    funext j
    cases j with
    | inl j => exact mapTape_apply (letter blank mark) (x.tape j) (ops j)
    | inr j => exact unchanged (work j)

private theorem roll (hne : blank ≠ mark) (work : I → TM.Tape A) (i a : ℕ) :
    Trace (TM.advance M) ⟨.inl .rollover, counters blank mark i a work⟩ (i+1)
      (slot blank mark start work 0 (a+i+1)) := by
  induction i generalizing a with
  | zero =>
    simpa [counters, slot, RoundControl.cfg,continuation] using Trace.single (control_step blank mark start trial accept hne work
      (RoundControl.begin_round a))
  | succ i ih =>
    have fst := control_step blank mark start trial accept hne work (RoundControl.transfer i a)
    have rest := ih (a+1)
    rw [show i+1+1 = 1+(i+1) by omega, show a+(i+1)+1 = a+1+i+1 by omega]
    exact Trace.cons fst rest

/-- The unsuccessful return and movement to the next slot are both charged. -/
theorem retry (hne : blank ≠ mark) (work : I → TM.Tape A) (i a : ℕ)
    {x : TM.Config A Q (Index I)} (restored : x.tape = counters blank mark i a work)
    (h : TM.advance trial x = none) (ha : accept x.pc = false) :
    ∃ t ≤ i+3, Trace (TM.advance M) (enter x) t
      (slot blank mark start work (next i a).1 (next i a).2) := by
  have first := finish_retry blank mark start trial accept h ha
  rw [restored] at first
  cases a with
  | zero =>
    have mid := control_step blank mark start trial accept hne work (RoundControl.enter_rollover i)
    have last := roll blank mark start trial accept hne work i 0
    refine ⟨1+(1+(i+1)),by omega,?_⟩
    simpa [next] using Trace.cons first (Trace.cons mid last)
  | succ a =>
    exact ⟨2,by omega,Trace.cons first (.single (control_step blank mark start trial accept hne work
      (RoundControl.next_slot i a)))⟩

end
end ScheduleMachine

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleMachineRun
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Correctness, time, and space of the physical round loop

A restartable executor operates on the whole tape family and returns the current
slot's result. A failed slot restores its entry layout. The outer control checks
this return, updates the two persistent counters and starts the next attempt.
The proof combines exact physical traces and common absolute head intervals
through successive attempts and rounds.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ScheduleMachine

open IntegerMultiplication

private theorem bounded_trans {A Q I : Type} {m : TM.Rule A Q I} {lo hi : I → ℤ}
    {x y z : TM.Config A Q I} {u v : ℕ}
    (left : bounded m lo hi x y u) (right : bounded m lo hi y z v) :
    bounded m lo hi x z (u+v) := by
  obtain ⟨t,ht,hs⟩ := left
  obtain ⟨k,hk,hz⟩ := right
  exact ⟨_,Nat.add_le_add ht hk,hs.trans hz⟩

private theorem delivered_join {A Q I α : Type} {m : TM.Rule A Q I} {lo hi : I → ℤ}
    {P : α → TM.Config A Q I → Prop} {x y z : TM.Config A Q I}
    {u v : ℕ} {left right : Option α} (h : delivered m lo hi P x y u left)
    (g : delivered m lo hi P y z v right) :
    delivered m lo hi P x z (u+v) (first left right) := by
  cases left with
  | some a =>
    obtain ⟨b,⟨k,hk,hrun⟩,hhalt,hp⟩ := h
    exact ⟨b,⟨k,by omega,hrun⟩,hhalt,hp⟩
  | none =>
    cases right with
    | none => exact bounded_trans h g
    | some a =>
      obtain ⟨c,pre,halt,hp⟩ := g
      exact ⟨c,bounded_trans h pre,halt,hp⟩

variable {A Q I α : Type} [Finite A]
variable (blank mark : A) (start : Q) (trial : TM.Rule A Q (Index I)) (accept : Q → Bool)
    (work : I → TM.Tape A)
local notation "M" => rule blank mark start trial accept
local notation "slotAt" => slot blank mark start work

variable {blank mark start trial accept work}
variable {lo hi : Index I → ℤ} {P : α → TM.Config A (PC Q) (Index I) → Prop}
    {answer : ℕ → ℕ → Option α} {charge : ℕ → ℕ → ℕ}

private theorem slot_run (hne : blank ≠ mark) {i a : ℕ}
    (fits : ∀ j, lo j + (i+3 : ℕ) ≤ (counters blank mark i a work j).pos ∧
      (counters blank mark i a work j).pos ≤ hi j - (i+3 : ℕ))
    (attempt : AttemptReturns blank mark start trial accept work lo hi P answer charge i a) :
    delivered M lo hi P (slotAt i a) (slotAt (next i a).1 (next i a).2)
      (charge i a + (i+3)) (answer i (2^a)) := by
  obtain ⟨t,z,ht,hrun,halt,result⟩ := attempt
  have first := run_fenced blank mark start trial accept hrun
  cases ho : answer i (2^a) with
  | some v =>
    rw [ho] at result
    exact ⟨enter z,⟨t,by omega,first⟩,finish_accept blank mark start trial accept halt result.1,
      result.2⟩
  | none =>
    rw [ho] at result
    obtain ⟨k,hk,last⟩ := retry blank mark start trial accept hne work i a result.2 halt result.1
    have hfit := fencedRun_of_call_clock last (i+3) hk (by
      intro j; simpa [enter,result.2] using fits j)
    exact ⟨t+k,Nat.add_le_add ht hk,first.trans hfit⟩

private theorem slot_range (hne : blank ≠ mark) (s : ℕ)
    (fits : ∀ i a, i+a ≤ s → ∀ j, lo j + (i+3 : ℕ) ≤ (counters blank mark i a work j).pos ∧
      (counters blank mark i a work j).pos ≤ hi j - (i+3 : ℕ))
    (attempts : ∀ i a, i+a < s →
      AttemptReturns blank mark start trial accept work lo hi P answer charge i a)
    (i k : ℕ) (h : i+k ≤ s) :
    delivered M lo hi P (rangeStart blank mark start work i k) (slotAt 0 (i+k))
      (Schedule.slotCost (fun i a => charge i a + (i+3)) i k) (Schedule.slots answer i k) := by
  induction k generalizing i with
  | zero =>
    simp only [rangeStart,Nat.add_zero,Schedule.slotCost,Schedule.slots,delivered]
    refine ⟨0,le_rfl,.nil _,?_⟩
    intro t ht z hz j
    obtain rfl : t = 0 := by omega
    have := trace_endpoint_unique hz (.nil _)
    subst z
    obtain ⟨hl,hr⟩ := fits 0 i (by omega) j
    change lo j ≤ (counters blank mark 0 i work j).pos ∧ (counters blank mark 0 i work j).pos ≤ hi j
    omega
  | succ k ih =>
    have pre := slot_run hne (fits i k (by omega)) (attempts i k (by omega))
    have post := ih (i+1) (by omega)
    have he : slotAt (next i k).1 (next i k).2 = rangeStart blank mark start work (i+1) k := by
      cases k <;> rfl
    rw [he] at pre
    have all := delivered_join pre post
    rw [show (i+1)+k=i+(k+1) by omega] at all
    exact all

/-- The first answer of all rounds up to `s` is obtained by a genuine halting
trace of the fixed scheduler. The full prefix fits the common fence, and all
slot costs, counter movement and return checks are charged. -/
theorem through_run (hne : blank ≠ mark) (s : ℕ)
    (fits : ∀ i a, i+a ≤ s → ∀ j, lo j + (i+3 : ℕ) ≤ (counters blank mark i a work j).pos ∧
      (counters blank mark i a work j).pos ≤ hi j - (i+3 : ℕ))
    (attempts : ∀ i a, i+a < s →
      AttemptReturns blank mark start trial accept work lo hi P answer charge i a)
    {v : α} (ok : Schedule.through answer s = some v) :
    ∃ z t, t ≤ Schedule.prefixCost (fun r =>
        Schedule.slotCost (fun i a => charge i a + (i+3)) 0 r) s ∧
      FencedRun M lo hi (slotAt 0 0) t z ∧ TM.advance M z = none ∧ P v z := by
  have pre (r : ℕ) (hr : r ≤ s) :
      delivered M lo hi P (slotAt 0 0) (slotAt 0 r)
        (Schedule.prefixCost (fun u => Schedule.slotCost (fun i a => charge i a+(i+3)) 0 u) r)
        (Schedule.through answer r) := by
    induction r with
    | zero =>
      refine ⟨0,le_rfl,.nil _,?_⟩
      intro k hk z hz j
      obtain rfl : k = 0 := by omega
      have := trace_endpoint_unique hz (.nil _)
      subst z
      obtain ⟨hl,hh⟩ := fits 0 0 (by omega) j
      change lo j ≤ (counters blank mark 0 0 work j).pos ∧ (counters blank mark 0 0 work j).pos ≤ hi j
      omega
    | succ r ih =>
      have previous := ih (by omega)
      have current := slot_range hne s fits attempts 0 (r+1) (by omega)
      simp only [Nat.zero_add] at current
      exact delivered_join previous current
  have h := pre s le_rfl
  rw [ok] at h
  obtain ⟨z,⟨t,ht,run⟩,halt,correct⟩ := h
  exact ⟨z,t,ht,run,halt,correct⟩

end ScheduleMachine

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSlotLayout
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Scheduler cursor, unary candidate input, and binary clock tape layout -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.SlotLayout
open IntegerMultiplication TM Timed
open _root_.OAI.Computability.NearSquareRoot.Uniform.Timed (mapTape)
variable {A Q I : Type} [DecidableEq I]

section
variable (start : Q) (input : I → Tape A) (idx : I) (blank mark : A) (lit : PublishedAttempt.Symbol A)
    (lo hi : I → ℤ)
local notation "F" => frame start input idx blank mark lit lo hi
local notation "C" => code blank mark lit (lo idx) (hi idx)

theorem cursor_eq (i a u v : ℕ) (b : Bool) :
    F i a u v (.inl b) = SlotTracks.tape (C (b,false)) (RoundExpose.cursor (if b then a else i)) := by
  cases b <;> apply congrArg (Tape.mk _) <;> funext d
  · change (if decide ((i : ℤ)+d=0) then (some true,lit) else (none,lit)) =
      ((if decide ((i : ℤ)+d=0) then some true else none),lit)
    cases decide ((i : ℤ)+d=0) <;> rfl
  · change (if decide ((a : ℤ)+d=0) then (some true,lit) else (none,lit)) =
      ((if decide ((a : ℤ)+d=0) then some true else none),lit)
    cases decide ((a : ℤ)+d=0) <;> rfl

end
end Uniform.SlotLayout

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSlotBackground
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Blank symbols on the scheduler's work, clock, and output tapes -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.SlotBlank

open IntegerMultiplication TM
variable {A Q I : Type}

theorem perm_cursor_eq (rawBlank : A) (lit : PublishedAttempt.Symbol A) (b : Bool) :
    perm (I := I) rawBlank lit (.inl b) = Equiv.refl _ := rfl

theorem perm_output_eq (rawBlank : A) (lit : PublishedAttempt.Symbol A) :
    perm (I := I) rawBlank lit (.inr none) = Equiv.refl _ := rfl

end Uniform.SlotBlank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSlotBootstrap
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.CommonAlphabet.Align.side_step _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Installing an initial scheduler frame from a fenced-tape computation

The raw computation synchronously writes a working symbol and its rollback
snapshot. Once it halts, one stationary step places cursor and frontier marks
under the heads. When the raw computation returns its heads to zero, all these
marks lie at the absolute origin.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.SlotBoot

open IntegerMultiplication TM SlotLayout
variable {A G I : Type}

variable (rawBlank : A) (m : Rule (Fence.Symbol A) G I) (lit : PublishedAttempt.Symbol A)

private theorem write_staged (raw : I → Tape (Fence.Symbol A)) (op : I → Fence.Symbol A × Move)
    (j : Axis I) :
    (staged lit raw j).apply (writeWork (fun i => (staged lit raw i).view 0) op j) =
      staged lit (fun k => (raw k).apply (op k)) j := by
  obtain b | (_ | (k | b)) := j
  · simp [staged, writeWork, Tape.apply, Move.shift]
  · simp [staged, writeWork, Tape.apply, Move.shift]
  · simp only [staged, writeWork, Tape.apply, Tape.mk.injEq, true_and]
    funext p
    by_cases h : p + (op k).2.shift = 0 <;> simp [h]
  · simp [staged, writeWork, Tape.apply, Move.shift]

private theorem read_staged (raw : I → Tape (Fence.Symbol A)) (k : I) :
    readWork rawBlank ((staged lit raw (.inr (some (.inl k)))).view 0) = (raw k).view 0 := rfl

private theorem step {x y : Config (Fence.Symbol A) G I} (h : advance m x = some y) :
    advance (rule rawBlank m) ⟨some x.pc, staged lit x.tape⟩ =
      some ⟨some y.pc, staged lit y.tape⟩ := by
  cases e : m x.pc (fun k => (x.tape k).view 0) with
  | none => simp [advance, e] at h
  | some a =>
    obtain ⟨q, op⟩ := a
    simp only [advance, e, Option.map_some, Option.some.injEq] at h
    subst y
    simp only [advance, rule, read_staged, e, Option.map_some, Option.some.injEq,
      Config.mk.injEq, true_and]
    exact funext (write_staged lit x.tape op)

theorem trace {x y : Config (Fence.Symbol A) G I} {k : ℕ} (h : Trace (advance m) x k y) :
    Trace (advance (rule rawBlank m)) ⟨some x.pc, staged lit x.tape⟩ k
      ⟨some y.pc, staged lit y.tape⟩ := by
  induction h with
  | nil => exact .nil _
  | cons h _ ih => exact .cons (step rawBlank m lit h) ih

private theorem install_staged (raw : I → Tape (Fence.Symbol A)) (j : Axis I) :
    (staged lit raw j).apply (install j ((staged lit raw j).view 0), .stay) = ready lit raw j := by
  obtain b | (_ | (k | b)) := j <;>
    simp only [staged, ready, install, Tape.apply, Move.shift, add_zero, Tape.mk.injEq, true_and] <;>
    funext p <;> by_cases h : p = 0 <;> simp [h, park, cell]

theorem finish {y : Config (Fence.Symbol A) G I} (stop : advance m y = none) :
    advance (rule rawBlank m) ⟨some y.pc, staged lit y.tape⟩ = some ⟨none, ready lit y.tape⟩ := by
  have h : m y.pc (fun k => (y.tape k).view 0) = none := by simpa [advance] using stop
  simp only [advance, rule, read_staged, h, Option.map_some, Option.some.injEq,
    Config.mk.injEq, true_and]
  exact funext (install_staged lit y.tape)

theorem bootstrap {x y : Config (Fence.Symbol A) G I} {k : ℕ}
    (run : Trace (advance m) x k y) (stop : advance m y = none) :
    Trace (advance (rule rawBlank m)) ⟨some x.pc, staged lit x.tape⟩ (k+1) ⟨none, ready lit y.tape⟩ :=
  (trace rawBlank m lit run).trans (.single (finish rawBlank m lit stop))

end Uniform.SlotBoot

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSlotCommonBlank
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Recode a physical slot by independent tape-alphabet permutations

Different tape banks may use different symbols on their infinite blank tails.
A fixed permutation on each head recodes the local read and write. Keeping the
permutations on the two counters and the designated output equal to the identity
preserves the scheduler interface, including literal publication and exact rollback.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.SlotBlank

open IntegerMultiplication TM ScheduleMachine

variable {A Q J : Type}

private theorem tape_apply (e : Equiv.Perm A) (x : Tape A) (op : A × Move) :
    (tape e x).apply (e op.1,op.2) = tape e (x.apply op) := by
  apply congrArg (Tape.mk _)
  funext k
  simp only [Tape.apply,tape,Function.comp_apply]
  split <;> rfl

theorem advance_config (e : J → Equiv.Perm A) (m : Rule A Q J) (x : Config A Q J) :
    advance (rule e m) (config e x) = (advance m x).map (config e) := by
  simp only [advance,rule,config,tape,Function.comp_apply,Equiv.symm_apply_apply,Option.map_map]
  cases h : m x.pc (fun j => (x.tape j).view 0) with
  | none => rfl
  | some action =>
    apply congrArg some
    apply congrArg (Config.mk _)
    funext j
    exact tape_apply (e j) (x.tape j) (action.2 j)

theorem trace (e : J → Equiv.Perm A) (m : Rule A Q J) {x y t} (h : Trace (advance m) x t y) :
    Trace (advance (rule e m)) (config e x) t (config e y) := by
  induction h with
  | nil => exact .nil _
  | cons hs _ ih => exact .cons (by rw [advance_config,hs]; rfl) ih

theorem fenced (e : J → Equiv.Perm A) (m : Rule A Q J) {lo hi x y t} (h : FencedRun m lo hi x t y) :
    FencedRun (rule e m) lo hi (config e x) t (config e y) := by
  refine ⟨trace e m h.1,fun k hk z run j => ?_⟩
  obtain ⟨w, hw, _⟩ := trace_split h.1 hk
  rw [trace_endpoint_unique run (trace e m hw)]
  exact h.2 k hk w hw j

variable {I V : Type} (e : Index I → Equiv.Perm A)

theorem counters_coded (cursor : ∀ b : Bool, e (.inl b) = Equiv.refl A) (blank mark : A)
    (i a : ℕ) (work : I → Tape A) :
    (fun j => tape (e j) (counters blank mark i a work j)) =
      counters blank mark i a (fun j => tape (e (.inr j)) (work j)) := by
  funext j
  cases j with
  | inl b => rw [cursor, tape_refl]; rfl
  | inr j => rfl

theorem attempts (cursor : ∀ b : Bool, e (.inl b) = Equiv.refl A)
    {blank mark : A} {start : Q} {m : Rule A Q (Index I)} {accept : Q → Bool} {work : I → Tape A}
    {lo hi : Index I → ℤ} {P P' : V → Config A (PC Q) (Index I) → Prop}
    {answer charge i a} (publish : ∀ v z, P v z → P' v (config e z))
    (h : AttemptReturns blank mark start m accept work lo hi P answer charge i a) :
    AttemptReturns blank mark start (rule e m) accept (fun j => tape (e (.inr j)) (work j))
      lo hi P' answer charge i a := by
  obtain ⟨t,z,cost,run,halt,result⟩ := h
  refine ⟨t,config e z,cost,?_,?_,?_⟩
  · simpa only [config,counters_coded e cursor] using fenced e m run
  · rw [advance_config,halt]; rfl
  · cases value : answer i (2^a) with
    | none =>
      simp only [value] at result
      exact ⟨result.1, by simpa only [config,result.2] using counters_coded e cursor blank mark i a work⟩
    | some v =>
      simp only [value] at result
      exact ⟨result.1,publish _ _ result.2⟩

end Uniform.SlotBlank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSlotCost
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Time and radius of a physical trial slot

The alphabet and tape count are fixed. The raw tape widths and publication
length may grow with the input, while the two slot counters contribute only
their current offsets to the common radius.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.SlotCost

variable (I : Type) [Fintype I]

/-- One constant bounds the physical slot for all inputs and all counter offsets. -/
theorem radius_le {W N n i a K H : ℕ} (hW : W ≤ K*(n+1)) (hN : N ≤ H*(n+1)) :
    radius I W N i a ≤ coefficient I K H*(n+i+a+1) := by
  let L := n+i+a+1
  let B := Fintype.card (I ⊕ Bool)*(2*(K+6)+1)
  have unit : 1 ≤ L := by dsimp [L]; omega
  have n_le : n+1 ≤ L := by dsimp [L]; omega
  have clock : 2*(a+3) ≤ 6*L := by dsimp [L]; omega
  have hw := hW.trans (Nat.mul_le_mul_left K n_le)
  have hn := hN.trans (Nat.mul_le_mul_left H n_le)
  have hs : space I W a ≤ B*L := by
    dsimp [space,B]
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    nlinarith only [hw,clock,unit]
  have inner : 8*space I W a+2*N+7 ≤ (8*B+2*H+7)*L := by
    nlinarith only [hs,hn,unit]
  have cap := Nat.mul_le_mul_left (Fintype.card (Option (I ⊕ Bool))) inner
  apply max_le
  · apply le_trans _ (Nat.mul_le_mul_right L (le_max_left _ _))
    dsimp [L]
    omega
  · apply le_trans _ (Nat.mul_le_mul_right L (le_max_right _ _))
    change space I W a+1+_ ≤ (B+1+Fintype.card (Option (I ⊕ Bool))*(8*B+2*H+7))*L
    nlinarith only [hs,cap,unit]

end Uniform.SlotCost

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSlotLift
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.perm_background _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.perm_cursor _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.perm_output _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Running a published attempt on the scheduler's physical tapes

The two cursor heads remain parked throughout the middle phase. The other
heads run the trial under an immutable tally track, including the published
output at the untagged output port.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.SlotLift

open IntegerMultiplication TM SlotLayout

variable {I D Q : Type}

variable (m : Rule D Q (Bank I)) (frame : Axis I → Tape (Option Bool × D))
    (tag : Bank I → ℤ → Option Bool)

@[simp] theorem mount_cursor (x : Config D Q (Bank I)) (b : Bool) :
    (mount frame tag x).tape (.inl b) = frame (.inl b) := by
  apply CommonTapes.extend_off
  simp [bankPort]

end Uniform.SlotLift

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSlotOrigins
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_cursor _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Common fences for the physical tally passes and the prepared trial -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.SlotLayout
open IntegerMultiplication TM
variable {A Q I : Type} [DecidableEq I]
variable (start : Q) (input : I → Tape A) (idx : I) (blank mark : A) (lit : PublishedAttempt.Symbol A)
    (lo hi : I → ℤ)

theorem raw_origins (inputOrigin : ∀ j, (input j).pos=0) (i : ℕ) (j : I) :
    ((raw start input idx blank mark i).tape j).pos=0 := by
  simp only [raw]
  split <;> simp [inputOrigin]

theorem published_origins (inputOrigin : ∀ j, (input j).pos=0) (i a : ℕ) (j : Bank I) :
    ((published start input idx blank mark lit lo hi i a).tape j).pos=0 := by
  obtain _ | (j|b) := j
  · rfl
  · exact raw_origins start input idx blank mark inputOrigin i j
  · rfl

end Uniform.SlotLayout

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleMultiplicationInputs
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite input families and the scheduler's absolute linear space radius -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ScheduleMachine

private theorem ofFn_get_cast (x : List Bool) {n : ℕ} (hx : x.length = n) :
    List.ofFn (fun k : Fin n => x.get (k.cast hx.symm)) = x := by
  subst n
  exact List.ofFn_get x

@[simp] theorem xbits_inputOfLists (n : ℕ) (hn : 0 < n) (x y : List Bool) (hx : x.length = n)
    (hy : y.length = n) : xbits (inputOfLists n hn x y hx hy) = x := ofFn_get_cast x hx

@[simp] theorem ybits_inputOfLists (n : ℕ) (hn : 0 < n) (x y : List Bool) (hx : x.length = n)
    (hy : y.length = n) : ybits (inputOfLists n hn x y hx hy) = y := ofFn_get_cast y hy

theorem exists_input (n : ℕ) (hn : 0 < n) (x y : List Bool) (hx : x.length = n) (hy : y.length = n) :
    ∃ u : Input n, xbits u = x ∧ ybits u = y :=
  ⟨inputOfLists n hn x y hx hy, xbits_inputOfLists .., ybits_inputOfLists ..⟩

theorem clog_two_succ_le (n : ℕ) : Nat.clog 2 (n+1) ≤ n := by
  apply Nat.clog_le_of_le_pow
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ]; omega

/-- The logarithmic scheduling counter fits a single absolute linear radius for
positive length. The computation of this bound uses only the fixed fallback's
constants `K,p` and the fixed drive/fence constants `D,E`. -/
theorem scheduler_radius (D E K p n s : ℕ) (hn : 0 < n)
    (hs : s ≤ Nat.clog 2 K + p * Nat.clog 2 (n+1) + 1) :
    (D+E+4)*(n+s+2) ≤ ((D+E+4)*(Nat.clog 2 K+p+4))*n := by
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  have hg := Nat.mul_le_mul_left p (clog_two_succ_le n)
  have hh : Nat.clog 2 K ≤ Nat.clog 2 K * n := by
    simpa using Nat.mul_le_mul_left (Nat.clog 2 K) hn
  rw [Nat.add_mul, Nat.add_mul]
  omega

end ScheduleMachine

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleMultiplication
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_cursor _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reduction of uniform multiplication to a restartable physical executor

The physical input setup and the slot executor are each a single finite-control
machine. A slot receives the index and the clock exponent on the two counter
heads. Every failed slot restores its full tape layout. The hypotheses below
separate these implementation obligations from the time and space analysis of
the round controller.

The polynomial fallback is used to bound the space of one halting execution.
Determinism identifies its halting time with that witnessed by each of the
arbitrarily fast comparison candidates.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ScheduleMachine

open IntegerMultiplication Filter

variable {A G Q I σ α : Type}

namespace MultiplierDriver

variable (d : MultiplierDriver A G Q I σ α)

variable [Finite A]

omit [Finite A] in
private theorem widen {R : Type} {M : TM.Rule A R (Index I)} {x z t} {B V : ℕ}
    (h : FencedRun M (fun _ => -(B : ℤ)) (fun _ => B) x t z) (hv : B ≤ V) :
    FencedRun M (fun _ => -(V : ℤ)) (fun _ => V) x t z := by
  refine ⟨h.1, fun u hu c hrun j => ?_⟩
  obtain ⟨left,right⟩ := h.2 u hu c hrun j
  dsimp only at left right ⊢
  omega

private theorem charge_bound (C r : ℕ) :
    Schedule.slotCost (charges C) 0 r ≤ 4*((C+3)+1)*2^r := by
  have h (i a : ℕ) : charges C i a ≤ (C+3)*(2^a+i+a+1) := by
    unfold charges
    rw [Nat.add_mul]
    have hz : 0 < 2^a := by positivity
    omega
  exact (Nat.le_add_right _ _).trans (Schedule.round_charge_le h r)

private theorem successful_round {D E C K p n s : ℕ} (h : d.Implements D E C K p) (x : Input n)
    {v : α} (ho : Schedule.through (d.answer n x) s = some v) :
    ∃ t z, t ≤ D*(n+1)+1 + Schedule.prefixCost (fun r => Schedule.slotCost (charges C) 0 r) s ∧
      FencedRun d.physical (fun _ => -(radius D E n s : ℤ)) (fun _ => radius D E n s)
        (TapeSequence.relabel Sum.inl (d.initial n x)) t z ∧
      TM.advance d.physical z = none ∧ d.output n x z.tape := by
  let B := radius D E n s
  have hB : 2*s+3 ≤ B := by dsimp [B,radius] <;> nlinarith
  have fits (i a : ℕ) (hia : i+a ≤ s) (j : Index I) :
      -(B : ℤ) + (i+3 : ℕ) ≤ (counters d.blank d.mark i a (d.work n x) j).pos ∧
      (counters d.blank d.mark i a (d.work n x) j).pos ≤ (B : ℤ) - (i+3 : ℕ) := by
    cases j with
    | inr j =>
      change _ ≤ (d.work n x j).pos ∧ (d.work n x j).pos ≤ _
      rw [h.origins]; omega
    | inl j =>
      cases j
      · change _ ≤ (i : ℤ) ∧ (i : ℤ) ≤ _
        omega
      · change _ ≤ (a : ℤ) ∧ (a : ℤ) ≤ _
        omega
  have attempts (i a : ℕ) (hia : i+a < s) :
      AttemptReturns d.blank d.mark d.beginTrial d.executor d.accept (d.work n x)
        (fun _ => -(B : ℤ)) (fun _ => B) (fun _ c => d.output n x c.tape)
        (d.answer n x) (fun j e => C*(2^e+j+e+1)) i a := by
    obtain ⟨t,z,hc,run,hhalt,how⟩ := h.slots n x i a
    have hle : E*(n+i+a+1) ≤ B := by
      dsimp [B,radius]
      exact Nat.mul_le_mul (by omega) (by omega)
    exact ⟨t,z,hc,widen run hle,hhalt,how⟩
  obtain ⟨z,t,ht,body,hz,correct⟩ := through_run h.letters.2.2.2 s fits attempts ho
  obtain ⟨u,g,hu,pre,hg,htapes⟩ := h.prepare n x
  have hpre : FencedRun d.setup (fun _ => -(B : ℤ)) (fun _ => B) (d.initial n x) u g := by
    have hle : D*(n+1) ≤ B := by
      dsimp [B,radius]
      exact Nat.mul_le_mul (by omega) (by omega)
    apply fencedRun_of_call_clock pre (D*(n+1)) hu
    intro j
    have initialPos : ((d.initial n x).tape j).pos = 0 := by
      simp [initial,initialConfig,TM.Tape.loaded]
    rw [initialPos]
    omega
  have afterSetup : FencedRun d.outer (fun _ => -(B : ℤ)) (fun _ => B)
      ⟨.inr d.beginTrial,g.tape⟩ t z := by
    simpa [htapes,slot] using body
  have total := TapeSequence.run_fenced d.setup d.outer (.inr d.beginTrial) hpre hg afterSetup
  have halted := (TapeSequence.run d.setup d.outer (.inr d.beginTrial) pre hg afterSetup.1 hz).2
  change t ≤ Schedule.prefixCost (fun r => Schedule.slotCost (charges C) 0 r) s at ht
  exact ⟨u+1+t,_,by omega,total,halted,correct⟩



/-- Once the common executor and its fixed-index candidates satisfy their local
contracts, one compiled tape machine satisfies the independent specification.
Neither the machine nor the visited-space constant depends on the exponent. -/
theorem uniformMultiplicationSpec [Finite G] [Finite Q] [Fintype I]
    {D E C K p : ℕ} (h : d.Implements D E C K p) : UniformMultiplicationSpec := by
  classical
  let R := (D+E+4) * (Nat.clog 2 K+p+4)
  let S := Fintype.card (Index I) * (2*R+1)
  have halts (n : ℕ) (x : Input n) :
      ∃ t z, Trace (TM.advance d.physical) (TapeSequence.relabel Sum.inl (d.initial n x)) t z ∧
        TM.advance d.physical z = none ∧ d.output n x z.tape ∧
        VisitsAtMost d.physical (TapeSequence.relabel Sum.inl (d.initial n x)) t (S*n) := by
    obtain ⟨t,v,hrun,ht⟩ := h.fallback n x
    obtain ⟨s,hs,hok⟩ := Schedule.polynomial_fallback_round hrun ht
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp hok
    obtain ⟨u,z,_,run,halt,correct⟩ := successful_round d h x hv
    have hradius : radius D E n s ≤ R * n := scheduler_radius D E K p n s x.property hs
    have wide := widen run hradius
    exact ⟨u,z,run.1,halt,correct,visitsAtMost_of_linear_fence R n x.property wide.2⟩
  choose time finish actual stop output visited using halts
  let cost (_n : ℕ) (_x : Input _n) (s : ℕ) := Schedule.slotCost (charges C) 0 s
  have ht : AllEpsilonBounds (Schedule.worstTime time) := by
    apply Schedule.allEpsilonBounds_of_schedule d.tick d.candidate time cost
      (4*((C+3)+1)) (D+1) (fun _ _ s => charge_bound C s) _ h.fast
    intro n x s yes
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp yes
    obtain ⟨t,z,hbound,run,halt,_⟩ := successful_round d h x hv
    obtain ⟨heq,_⟩ := halting_trace_unique (actual n x) (stop n x) run.1 halt
    change time n x ≤ (D+1)*(n+1) + Schedule.prefixCost (fun r => Schedule.slotCost (charges C) 0 r) s
    rw [heq, Nat.add_mul]
    omega
  refine ⟨A,G ⊕ PC Q,Index I,inferInstance,inferInstance,inferInstance,d.bit,d.sep,d.blank,
    .inr d.inp,.inr d.out,.inl d.beginSetup,d.physical,Schedule.worstTime time,S,
    h.letters.1,h.letters.2.1,h.letters.2.2.1,(allEpsilonBounds_iff_forall_pos _).mp ht,?_⟩
  intro n hn b c hb hc
  obtain ⟨x,rfl,rfl⟩ := exists_input n hn b c hb hc
  obtain ⟨bits,word,length,value⟩ := output n x
  exact ⟨time n x,finish n x,bits,actual n x,stop n x,word,length,value,
    Schedule.le_worstTime time n x,visited n x⟩

end MultiplierDriver
end ScheduleMachine

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSlotDriver
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform multiplication from one finite indexed candidate interpreter -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.IndexedSlot
open IntegerMultiplication TM ScheduleMachine Filter
variable {A Q I G : Type}

namespace Source
variable (s : Source A Q I) [Fintype I] [DecidableEq I]

omit [Fintype I] in
theorem input_origins (n : ℕ) (x : Input n) (j : I) : (s.input n x j).pos=0 := by
  simp [input,initialConfig,Tape.loaded]

omit [Fintype I] [DecidableEq I] in
theorem pristine (n : ℕ) (x : Input n) (out : s.out ≠ s.inp) :
    (s.input n x s.out).absolute = fun _ => s.blank := by
  funext p
  simp only [input,initialConfig,out,ite_false, if_false,Tape.absolute,Tape.loaded,Int.sub_zero]
  cases p <;> simp

variable [Finite A]

theorem implementation (lo hi : ℕ → I → ℤ) {W K p D : ℕ} (c : s.Comparison lo hi W K p)
    (setup : Rule (SlotLayout.Letter A) G (SlotLayout.Axis I)) (first : G)
    (init : ∀ n x, ∃ t y, t≤D*(n+1) ∧
      Trace (advance setup) ((s.driver lo hi setup first).initial n x) t y ∧ advance setup y=none ∧
      y.tape = counters (symbol s.blank) (some true,literal s.blank) 0 0 ((s.driver lo hi setup first).work n x)) :
    (s.driver lo hi setup first).Implements D (SlotCost.coefficient I W 2) 120 K p := by
  let d := s.driver lo hi setup first
  have inj : Function.Injective (@symbol A) := by
    intro u v h
    have z := congrArg (fun a : SlotLayout.Letter A => a.2.val) h
    simpa [symbol,literal,Rollback.duplicate] using z
  refine ⟨⟨inj.comp c.letters.1,fun b => ⟨inj.ne (c.letters.2.1 b).1,inj.ne (c.letters.2.1 b).2⟩,
    inj.ne c.letters.2.2,by simp [driver,symbol]⟩,?_,init,?_,?_,?_⟩
  · intro n x j
    exact SlotLayout.published_origins s.start (s.input n x) s.idx s.blank s.unary (literal s.blank)
      (lo n) (hi n) (s.input_origins n x) 0 0 j
  · intro n x i a
    have h := slots_q684 s.m s.start (s.input n x) s.idx s.out c.separate.1 s.blank s.unary s.bit
      (literal s.blank) (fun b => literal (s.bit b)) s.decode c.decoding.1 c.decoding.2
      (lo n) (hi n) (s.input_origins n x) (c.origin n) (s.pristine n x c.separate.2.1)
      (Valid n x) (2*n) i a (fun h k => by
        obtain ⟨z,good,out⟩ := c.sound n x i h k
        exact ⟨z,good.1.le,good,out⟩)
    have coded := SlotBlank.attempts (SlotBlank.perm s.blank (literal s.blank))
      (SlotBlank.perm_cursor_eq s.blank (literal s.blank))
      (P' := fun _ z => d.output n x z.tape) (fun _ z ⟨word,valid,out⟩ =>
        ⟨word,by simpa only [d,driver,symbol,SlotBlank.config,SlotBlank.perm_output_eq,SlotBlank.tape_refl] using out,valid⟩) h
    obtain ⟨t,z,tc,run,halt,out⟩ := coded
    have wid := SlotCost.radius_le (i:=i) (a:=a) I (c.widths n) (H := 2) (show 2*n≤2*(n+1) by omega)
    refine ⟨t,z,tc,⟨run.1,?_⟩,halt,out⟩
    intro k hk y pre j
    obtain ⟨ll,rr⟩ := run.2 k hk y pre j
    dsimp only at ll rr ⊢
    omega
  · intro n x
    obtain ⟨t,y,run,halt,tc⟩ := c.fallback n x
    exact ⟨t+1,_,Fence.trial_complete _ _ _ (by omega) run.1 halt (fun hk pre => run.2 _ hk _ pre),tc⟩
  · intro j
    obtain ⟨i,H,hH,he⟩ := c.fast j
    refine ⟨i,H,hH,?_⟩
    filter_upwards [he] with n h x
    obtain ⟨t,y,run,halt,cost⟩ := h x
    exact ⟨t+1,_,Fence.trial_complete _ _ _ (by omega) run.1 halt (fun hk pre => run.2 _ hk _ pre),cost⟩

end Source
end Uniform.IndexedSlot

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSlotInitial
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.SM.Action.instFinite _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_pop _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_push _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_skip _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.pc_size _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Literal input and the common-blank physical scheduler frame -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.IndexedSlot.Source
open IntegerMultiplication TM ScheduleMachine SlotLayout Timed
open _root_.OAI.Computability.NearSquareRoot.Uniform.Timed (mapTape)
variable {A Q G I : Type} [DecidableEq I]
variable (s : Source A Q I)

omit [DecidableEq I] in
private theorem perm_raw (j : I) :
    SlotBlank.perm s.blank (literal s.blank) (.inr (some (.inl j))) = Equiv.refl _ := by
  classical
  change Equiv.swap (symbol s.blank) (symbol s.blank) = Equiv.refl _
  simp

private theorem tags_empty (j : Bank I) (p : ℤ) : tags s.idx 0 0 j p = none := by
  obtain _ | (k|b) := j
  · rfl
  · simp [tags,RoundExpose.word]
  · cases b <;> simp [tags,RoundExpose.word]

theorem marked_ready (n : ℕ) (x : Input n) (lo hi : I → ℤ) (distinct : s.idx ≠ s.inp) :
    SlotBoot.ready (literal s.blank) (fun j => Fence.markedTape (lo j) (hi j) (s.input n x j)) =
      frame s.start (s.input n x) s.idx s.blank s.unary (literal s.blank) lo hi 0 0 0 0 := by
  have empty : (_root_.OAI.Computability.NearSquareRoot.Uniform.SlotLayout.raw s.start (s.input n x) s.idx s.blank s.unary 0).tape = s.input n x := by
    funext k
    by_cases hk : k=s.idx
    · subst k
      simp [_root_.OAI.Computability.NearSquareRoot.Uniform.SlotLayout.raw,input,initialConfig,distinct,RoundExpose.word,Tape.loaded,Tape.mk.injEq]
      funext p
      cases p <;> rfl
    · simp [_root_.OAI.Computability.NearSquareRoot.Uniform.SlotLayout.raw,hk]
  have origins := s.input_origins n x
  funext j
  obtain b | (_ | (k|b)) := j
  · rw [cursor_eq]
    cases b <;> simp [SlotBoot.ready,SlotTracks.tape,code,RoundExpose.cursor,RoundControl.cursor,
      RoundExpose.letter]
  · apply congrArg (Tape.mk _)
    funext p
    cases p <;> rfl
  · simp [frame,counters,ScheduleMachine.mount,work,SlotTracks.dataCfg,SlotTracks.dataTape,tags_empty,
      published,Release.active,Copy.beginCopy,Restart.start,Restart.active,Frontier.config,Frontier.tape,
      Rollback.origins,Rollback.snapshot,Tape.absolute,Attempt.entry,Timed.pack,_root_.OAI.Computability.NearSquareRoot.Uniform.Timed.mapTape,Fence.marked,
      Fence.markedTape,SlotBoot.ready,SlotBoot.cell,empty,origins]
  · cases b <;>
      simp [frame,counters,ScheduleMachine.mount,work,SlotTracks.dataCfg,SlotTracks.dataTape,tags_empty,
        published,Release.active,Copy.beginCopy,Restart.start,Restart.active,Frontier.config,Frontier.tape,
        Rollback.origins,Rollback.snapshot,Tape.absolute,Attempt.entry,Timed.pack,_root_.OAI.Computability.NearSquareRoot.Uniform.Timed.mapTape,clock,
        SlotBoot.ready,SlotBoot.cell,RoundExpose.word,Tape.loaded] <;>
      funext p <;> cases p <;> rfl

omit [DecidableEq I] in
private theorem initialized_tape (w : List A) :
    let raw := unmarked (Tape.loaded s.blank w)
    (⟨raw.pos,fun p => SlotBoot.park (raw.view p)⟩ : Tape (Letter A)) =
      Tape.loaded (symbol s.blank) (w.map symbol) := by
  apply congrArg (Tape.mk _)
  funext p
  cases p with
  | negSucc => rfl
  | ofNat k =>
    simp only [TM.Tape.loaded,List.getElem?_map,unmarked]
    cases w[k]? <;> rfl

theorem literal_start (n : ℕ) (x : Input n) (first : G) :
    SlotBlank.config (SlotBlank.perm s.blank (literal s.blank))
      (⟨some first,SlotBoot.staged (literal s.blank) (fun j => unmarked (s.input n x j))⟩ :
        Config (Letter A) (Option G) (Axis I)) =
    initialConfig (some first) (.inr (some (.inl s.inp)) : Axis I) (fun b => symbol (s.bit b))
      (symbol s.sep) (symbol s.blank) (xbits x) (ybits x) := by
  apply congrArg (Config.mk _)
  funext j
  obtain b | (_ | (k|b)) := j
  · apply congrArg (Tape.mk _)
    funext p
    simp [SlotBoot.staged,symbol]
    cases p <;> rfl
  · apply congrArg (Tape.mk _)
    funext p
    simp [SlotBoot.staged,symbol]
    cases p <;> rfl
  ·
    rw [perm_raw,SlotBlank.tape_refl]
    change (⟨_,fun p => SlotBoot.park ((unmarked (s.input n x k)).view p)⟩ : Tape _) = _
    simp only [input,initialConfig]
    rw [initialized_tape]
    by_cases hk : k=s.inp <;> simp [hk,List.map_map,Function.comp_def]
  · apply congrArg (Tape.mk _)
    funext p
    change SlotBlank.perm s.blank (literal s.blank) (.inr (some (.inr b)) : Axis I)
      (SlotBlank.background s.blank (literal s.blank) (.inr (some (.inr b)) : Axis I)) = _
    rw [SlotBlank.perm_background]
    simp [symbol]
    cases p <;> rfl

/-- Lift a raw finite fence installer to the literal input interface. One
stationary transition installs both cursor tags and all rollback origins. -/
theorem initialize_frame [Fintype I] (n : ℕ) (x : Input n) (lo hi : ℕ → I → ℤ) (distinct : s.idx ≠ s.inp)
    (m : Rule (Fence.Symbol A) G I) (first : G) {k y}
    (run : Trace (advance m) ⟨first,fun j => unmarked (s.input n x j)⟩ k y)
    (halt : advance m y=none)
    (installs : y.tape=fun j => Fence.markedTape (lo n j) (hi n j) (s.input n x j)) :
    let perm := SlotBlank.perm (I:=I) s.blank (literal s.blank)
    let pre := SlotBlank.rule perm (SlotBoot.rule s.blank m)
    let d := s.driver (lo) (hi) pre (some first)
    ∃ z, Trace (advance pre) (d.initial n x) (k+1) z ∧ advance pre z=none ∧
      z.tape = counters (symbol s.blank) (some true,literal s.blank) 0 0 (d.work n x) := by
  let e := SlotBlank.perm (I:=I) s.blank (literal s.blank)
  let pre := SlotBoot.rule s.blank m
  let physical := SlotBlank.rule e pre
  let d := s.driver lo hi physical (some first)
  have tr := SlotBoot.bootstrap s.blank m (literal s.blank) run halt
  have hist := SlotBlank.trace e pre tr
  rw [s.literal_start] at hist
  refine ⟨_,hist,?_,?_⟩
  · rw [SlotBlank.advance_config,SlotBoot.halt];rfl
  · change (fun j => SlotBlank.tape (e j) (SlotBoot.ready (literal s.blank) y.tape j)) = _
    rw [installs,s.marked_ready n x (lo n) (hi n) distinct]
    apply SlotBlank.counters_coded e (SlotBlank.perm_cursor_eq s.blank (literal s.blank))

end Uniform.IndexedSlot.Source

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSlotInstallCells
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.CommonAlphabet.Align.side_step _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_cursor _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Absolute cell contents during installation of the shared raw tape fences -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.SlotInstall
open IntegerMultiplication TM
variable {A I Q : Type}

theorem origin_run (f : I → ℤ → A) (L : ℕ) (hL : 0 < L) (b a right : Bool) (left : I → Bool) :
    Trace (advance (originRule b)) (base false (paint f L a right left)) 1
      (base true (paint f L b right left)) := by
  apply Trace.single
  simp only [advance,originRule,Option.map_some,Option.some.injEq,Config.mk.injEq,true_and,
    base,Tape.apply,Move.shift,Int.add_zero]
  funext j
  apply congrArg (Tape.mk 0)
  funext p
  by_cases h : p=0
  · subst p
    simp [stamp,paint,show (0 : ℤ) ≠ -(L : ℤ) by omega,show (0 : ℤ) ≠ L by omega]
  · simp [paint,h]

theorem origin_halt (b : Bool) (f : I → ℤ → Fence.Symbol A) :
    advance (originRule b) (base true f) = none := rfl

theorem plain_eq [DecidableEq I] (inp : I) (blank : A) (s : List A) (q : Q) :
    (⟨q,plain inp blank s⟩ : Config (Fence.Symbol A) Q I) =
      base q (paint (fun j => (loaded inp blank s j).view) s.length false false (fun _ => false)) := by
  apply congrArg (Config.mk q)
  funext j
  apply congrArg (Tape.mk 0)
  funext p
  cases p with
  | negSucc => rfl
  | ofNat k =>
    simp [paint,loaded,Tape.loaded,List.getElem?_map,FenceInit.plain]
    cases (if j=inp then s else [])[k]? <;> rfl

theorem read_nonblank [DecidableEq I] (inp : I) (blank : A) (s : List A) (hn : blank ∉ s)
    {k : ℕ} (hk : k < s.length) : (loaded inp blank s inp).view k ≠ blank := by
  simp only [loaded,ite_true, if_true,Tape.loaded,List.getElem?_eq_getElem hk,Option.getD_some]
  intro h
  exact hn (h ▸ List.getElem_mem hk)

theorem read_end [DecidableEq I] (inp : I) (blank : A) (s : List A) :
    (loaded inp blank s inp).view s.length = blank := by simp [loaded,Tape.loaded]

end Uniform.SlotInstall

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSlotInstallPhase
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.CommonAlphabet.Align.side_step _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_cursor _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# One signed fence-installation sweep

The gauge specifies when all heads have reached their endpoints. A stationary
write updates every endpoint, after which the gauge's origin tells every head
when to halt. Each physical head can move in its own fixed direction.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.InstallPass
open IntegerMultiplication TM

variable {A I : Type}

private theorem move (f : ℤ → A) (p : ℤ) (d : Move) :
    (atHead f p).apply (f p,d) = atHead f (p+d.shift) := by
  simp only [Tape.apply,atHead,Tape.mk.injEq,true_and]
  funext k
  split <;> congr 1 <;> omega

private theorem paint (f : ℤ → A) (p : ℤ) (z : A) :
    (atHead f p).apply (z,.stay) = atHead (Function.update f p z) p := by
  simp only [atHead,Tape.apply,Move.shift,Int.add_zero,Tape.mk.injEq,true_and]
  funext k
  by_cases h : k = 0 <;> simp [h]

private theorem reading (f : ℤ → A) (p : ℤ) : (atHead f p).view 0 = f p := by
  simp [atHead]

variable (positive : I → Bool) (gauge : I) (stop origin : A → Bool) (edit : I → A → A)
local notation "M" => rule positive gauge stop origin edit

private theorem outward (f : I → ℤ → A) (k : ℕ)
    (h : stop (f gauge (gaugePos positive gauge k)) = false) :
    advance M (layout positive f k false) = some (layout positive f (k+1) false) := by
  simp only [advance,rule,reading,layout,h,Bool.false_eq_true,ite_false, if_false,
    Option.map_some,Option.some.injEq,Config.mk.injEq,true_and]
  funext j
  simp only [move,gaugePos,direction]
  cases positive j <;> simp [Move.shift,add_comm]

private theorem outward_run (f : I → ℤ → A) (L : ℕ)
    (h : ∀ k : ℕ, k < L → stop (f gauge (gaugePos positive gauge k)) = false) :
    Trace (advance M) (layout positive f 0 false) L (layout positive f L false) := by
  induction L with
  | zero => exact .nil _
  | succ L ih =>
    exact (ih (fun j hj => h j (by omega))).trans (.single (outward positive gauge stop origin edit f L (h L (by omega))))

private theorem turn (f : I → ℤ → A) (L : ℕ) (h : stop (f gauge (gaugePos positive gauge L)) = true) :
    advance M (layout positive f L false) = some (layout positive (mark positive f L edit) L true) := by
  simp only [advance,rule,reading,layout,h,Bool.false_eq_true,ite_false, if_false,ite_true, if_true,
    Option.map_some,Option.some.injEq,Config.mk.injEq,true_and]
  funext j
  exact paint _ _ _

private theorem inbound (f : I → ℤ → A) (k : ℕ)
    (h : origin (f gauge (gaugePos positive gauge (k+1))) = false) :
    advance M (layout positive f (k+1) true) = some (layout positive f k true) := by
  simp only [advance,rule,reading,layout,h,ite_true, if_true,Bool.false_eq_true,ite_false, if_false,
    Option.map_some,Option.some.injEq,Config.mk.injEq,true_and]
  funext j
  simp only [move,gaugePos,direction]
  cases positive j <;> simp [Move.shift]

private theorem inbound_run (f : I → ℤ → A) (L : ℕ)
    (h : ∀ k : ℕ, 0 < k → k ≤ L → origin (f gauge (gaugePos positive gauge k)) = false) :
    Trace (advance M) (layout positive f L true) L (layout positive f 0 true) := by
  induction L with
  | zero => exact .nil _
  | succ L ih =>
    simpa [Nat.add_comm] using (Trace.cons (inbound positive gauge stop origin edit f L (h (L+1) (by omega) le_rfl))
      (ih (fun j hj hL => h j hj (by omega))))

/-- The two passes restore all head coordinates. The stationary endpoint edit
costs one transition, including for a sweep of length zero. -/
theorem run (f : I → ℤ → A) (L : ℕ)
    (hbefore : ∀ k : ℕ, k < L → stop (f gauge (gaugePos positive gauge k)) = false)
    (hend : stop (f gauge (gaugePos positive gauge L)) = true)
    (hback : ∀ k : ℕ, 0 < k → k ≤ L →
      origin (mark positive f L edit gauge (gaugePos positive gauge k)) = false)
    (hzero : origin (mark positive f L edit gauge (gaugePos positive gauge 0)) = true) :
    Trace (advance M) (layout positive f 0 false) (2*L+1) (layout positive (mark positive f L edit) 0 true) ∧
    advance M (layout positive (mark positive f L edit) 0 true) = none := by
  constructor
  · rw [show 2*L+1 = L+1+L by omega]
    exact ((outward_run positive gauge stop origin edit f L hbefore).trans
      (.single (turn positive gauge stop origin edit f L hend))).trans
      (inbound_run positive gauge stop origin edit _ L hback)
  · simp only [advance,rule,reading,layout,hzero,ite_true, if_true,Option.map_none]

end Uniform.InstallPass

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSlotInstall
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_cursor _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Installing a symmetric fence on every raw tape

The first outward pass reads the input and marks its first trailing blank on
every tape. In each of the next two passes a different head measures that
distance by scanning to its right marker while all other heads move left.
Both passes rewind to the temporary origin stamps. The final tick at the
origin erases the stamps, leaving just the two endpoints and the original data.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.SlotInstall
open IntegerMultiplication TM
variable {A I : Type} [DecidableEq I]

omit [DecidableEq I] in
private theorem atHome {P : Type} (sign : I → Bool) (f : I → ℤ → P) (s : Bool) :
    InstallPass.layout sign f 0 s = base s f := by
  apply congrArg (Config.mk s)
  funext j
  exact InstallPass.layout_zero_tape sign f s j

private theorem left_marks (f : I → ℤ → A) (L : ℕ) (g : I) (old : I → Bool) :
    InstallPass.mark (along g) (paint f L true true old) L (writeLeft g) =
      paint f L true true (fun j => decide (j ≠ g) || old j) := by
  funext j p
  by_cases hj : j=g
  · subst j
    by_cases hp : p=(L:ℤ) <;> simp [InstallPass.mark,InstallPass.gaugePos,along,writeLeft,paint,hp]
  · by_cases hp : p= -(L:ℤ)
    · subst p
      simp [InstallPass.mark,InstallPass.gaugePos,along,writeLeft,paint,hj]
    · simp [InstallPass.mark,InstallPass.gaugePos,along,writeLeft,paint,hj,hp]

omit [DecidableEq I] in
private theorem sense (f : I → ℤ → A) (L : ℕ) (hL : 0<L) (old : I → Bool)
    (j : I) (k : ℕ) :
    rightEnd (paint f L true true old j (k:ℤ)) = decide (k=L) := by
  have hn : (k:ℤ) ≠ -(L:ℤ) := by omega
  by_cases hk : k=0
  · subst k
    simp [rightEnd,paint,hL.ne',Ne.symm hL.ne']
  · simp [rightEnd,paint,hk,hn]

omit [DecidableEq I] in
private theorem home (f : I → ℤ → A) (L : ℕ) (hL : 0<L) (old : I → Bool)
    (j : I) (k : ℕ) :
    atOrigin (paint f L true true old j (k:ℤ)) = decide (k=0) := by
  have hn : (k:ℤ) ≠ -(L:ℤ) := by omega
  by_cases hk : k=0 <;> simp [atOrigin,paint,hk,hn]

private theorem second_run (g : I) (f : I → ℤ → A) (L : ℕ) (hL : 0<L) (old : I → Bool) :
    let before := paint f L true true old
    let after := paint f L true true (fun j => decide (j≠g) || old j)
    Trace (advance (left g)) (base false before) (2*L+1) (base true after) ∧
      advance (left g) (base true after) = none := by
  have h := InstallPass.run (along g) g rightEnd atOrigin (writeLeft g) (paint f L true true old) L
  rw [left_marks f L g old] at h
  have run := h (fun k hk => by
    simp [along,InstallPass.gaugePos,sense f L hL,hk.ne]) (by
    simp [along,InstallPass.gaugePos,sense f L hL]) (fun k hk _ => by
    simp [along,InstallPass.gaugePos,home f L hL,hk.ne']) (by
    simp [along,InstallPass.gaugePos,atOrigin,paint])
  simpa only [atHome,left] using run

end Uniform.SlotInstall

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSlotInstallDriver
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The fixed packed-input prelude_ for the uniform multiplication driver

An input of two `n`-bit words has one separating symbol. The installer reads
the entire packed input, so the shared signed radius is exactly `2*n+1`.
The physical setup includes the stationary transition that stamps rollback
origins and initializes the two scheduler heads.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.IndexedSlot.Source
open IntegerMultiplication TM ScheduleMachine SlotLayout

variable {A Q I : Type}

variable (s : Source A Q I) [Fintype I] [DecidableEq I] [DecidableEq A]

omit [Fintype I] [DecidableEq I] [DecidableEq A] in
private theorem packed_length (n : ℕ) (x : Input n) : (packed s n x).length=2*n+1 := by
  simp [packed]
  omega

omit [Fintype I] [DecidableEq A] in
private theorem loaded_input (n : ℕ) (x : Input n) :
    SlotInstall.loaded s.inp s.blank (packed s n x) = s.input n x := by
  funext j
  by_cases h : j=s.inp <;> simp [SlotInstall.loaded,input,initialConfig,h,packed]

omit [Fintype I] [DecidableEq A] in
private theorem plain_input (n : ℕ) (x : Input n) :
    SlotInstall.plain s.inp s.blank (packed s n x) = fun j => unmarked (s.input n x j) := by
  rw [←loaded_input]
  funext j
  unfold SlotInstall.plain SlotInstall.loaded
  apply congrArg (Tape.mk 0)
  funext p
  cases p with
  | negSucc => rfl
  | ofNat k =>
    simp only [Tape.loaded,List.getElem?_map]
    cases (if j=s.inp then packed s n x else [])[k]? <;> rfl

end Uniform.IndexedSlot.Source

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSlotScaledBroadcast
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_cursor _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Broadcasting a measured fence to every head

The auxiliary tape carries a right-end bit at the measured absolute radius.
All heads advance to it, mark it, and rewind. Two mirrored passes then mark
the left boundary on every tape, using distinct input and auxiliary gauges.
The final stationary step removes the temporary origin bits.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.SlotScaledBroadcast
open IntegerMultiplication TM SlotInstall
open _root_.OAI.Computability.NearSquareRoot.Uniform.SlotInstall (atHome)
open _root_.OAI.Computability.NearSquareRoot.Uniform.SlotInstall (left)
open _root_.OAI.Computability.NearSquareRoot.Uniform.SlotInstall (second_run)
variable {A I : Type} [DecidableEq I]

private theorem broadcast_marks (f : I → ℤ → A) (L : ℕ) (hL : 0<L) (aux : I) :
    InstallPass.mark (fun _ => true) (seed f L aux) L (fun _ => writeRight) =
      paint f L true true (fun _ => false) := by
  funext j p
  by_cases h : p=(L:ℤ)
  · subst p
    simp [InstallPass.mark,InstallPass.gaugePos,seed,paint,writeRight,hL.ne']
  · simp [InstallPass.mark,InstallPass.gaugePos,seed,paint,h]

private theorem copy_run (f : I → ℤ → A) (L : ℕ) (hL : 0<L) (aux : I) :
    let after := paint f L true true (fun _ => false)
    Trace (advance (copy aux)) (base false (seed f L aux)) (2*L+1) (base true after) ∧
      advance (copy aux) (base true after) = none := by
  have h := InstallPass.run (fun _ : I => true) aux rightEnd atOrigin (fun _ => writeRight)
    (seed f L aux) L
  rw [broadcast_marks f L hL] at h
  have r := h (fun k hk => by simp [InstallPass.gaugePos,seed,paint,rightEnd,hk.ne])
    (by simp [InstallPass.gaugePos,seed,paint,rightEnd,hL.ne']) (fun k hk _ => by
      simp [InstallPass.gaugePos,paint,atOrigin,hk.ne']) (by
      simp [InstallPass.gaugePos,paint,atOrigin])
  simpa only [copy,atHome] using r

/-- Copy the marked radius to both endpoints of every tape and restore all
heads to zero. The three inter-program transitions are counted. -/
theorem run (inp aux : I) (distinct : inp ≠ aux) (f : I → ℤ → A) (L : ℕ) (hL : 0<L) :
    let last := base done (paint f L false true (fun _ => true))
    Trace (advance (rule inp aux)) (base start (seed f L aux)) (6*L+7) last ∧
      advance (rule inp aux) last = none := by
  let m : I → Bool := fun _ => false
  let a : I → Bool := fun j => decide (j≠aux) || m j
  have all : (fun j => decide (j≠inp) || a j) = (fun _ => true) := by
    funext j
    by_cases eq : j=inp
    · subst j; simp [a,distinct]
    · simp [eq]
  obtain ⟨r,rh⟩ := copy_run f L hL aux
  obtain ⟨l,lh⟩ := second_run aux f L hL m
  obtain ⟨g,gh⟩ := second_run inp f L hL a
  rw [all] at g gh
  have c := origin_run f L hL false true true (fun _ => true)
  have t₃ := TapeSequence.run _ _ false g gh c (origin_halt false _)
  have t₂ := TapeSequence.run _ _ (.inl false) l lh t₃.1 t₃.2
  have t₁ := TapeSequence.run _ _ (.inl false) r rh t₂.1 t₂.2
  rw [show 2*L+1+1+(2*L+1+1+(2*L+1+1+1))=6*L+7 by omega] at t₁
  exact t₁

end Uniform.SlotScaledBroadcast

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSlotScaledRuler
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.CommonAlphabet.Align.side_step _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_cursor _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Measuring a fixed multiple of the packed input length

In each of `D` passes the input and auxiliary heads move right together to
the first trailing blank. Only the input rewinds. After the last pass the
auxiliary head is at `D * L`; it sets its right boundary bit and rewinds.
All the other heads stay at the origin throughout. The number of passes is
stored in the finite control of the installer.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.SlotScaledRuler
open IntegerMultiplication TM
variable {A I : Type}

private theorem mov {S : Type} (f : ℤ → S) (p : ℤ) (d : Move) :
    (atHead f p).apply (f p,d) = atHead f (p+d.shift) := by
  simp only [Tape.apply,atHead,Tape.mk.injEq,true_and]
  funext j
  split <;> congr 1 <;> omega

private theorem write {S : Type} (f : ℤ → S) (p : ℤ) (b : S) :
    (atHead f p).apply (b,.stay) = atHead (Function.update f p b) p := by
  simp only [Tape.apply,atHead,Move.shift,Int.add_zero,Tape.mk.injEq,true_and]
  funext j
  by_cases h : j=0 <;> simp [h]

variable [DecidableEq I] [DecidableEq A]

omit [DecidableEq A] in
private theorem atZero {S Q : Type} (inp aux : I) (q : Q) (f : I → ℤ → S) :
    layout inp aux q f 0 0 = SlotInstall.base q f := by
  apply congrArg (Config.mk q)
  funext j
  simp [atHead,pick]

omit [DecidableEq A] in
private theorem slide {Q : Type} (m : Rule (Fence.Symbol A) Q I)
    (inp aux : I) (q q' : Q) (f : Contents) (x y x' y' : ℕ) (dir : I → Move)
    (ht : m q (fun j => f j (pick inp aux (x:ℤ) y 0 j)) =
      some (q',fun j => (f j (pick inp aux (x:ℤ) y 0 j),dir j)))
    (hp : ∀ j, pick inp aux (x:ℤ) y 0 j + (dir j).shift = pick inp aux (x':ℤ) y' 0 j) :
    advance m (layout inp aux q f x y) = some (layout inp aux q' f x' y') := by
  simp only [advance,layout,atHead,Int.add_zero,ht,Option.map_some,Option.some.injEq,
    Config.mk.injEq,true_and]
  funext j
  change (atHead (f j) _).apply (_,dir j)=atHead (f j) _
  rw [mov,hp]

variable (D : ℕ) (inp aux : I) (blank : A)
local notation "M" => rule D inp aux blank
local notation "cfg" => layout inp aux

private theorem scanStep (f : I → ℤ → A) (R k b : ℕ) (r : Fin (D+1))
    (hc : r.val ≠ 0) (hs : f inp k ≠ blank) :
    advance M (cfg (.scan r) (bare f R) k b) =
      some (cfg (.scan r) (bare f R) (k+1) (b+1)) := by
  apply slide M inp aux _ _ _ _ _ _ _ (pick inp aux .right .right .stay)
  · simp [rule, hc, pick, bare, SlotInstall.paint, hs]
  · intro j
    by_cases h : j=inp <;> by_cases h' : j=aux <;> simp_all [pick,Move.shift]

private theorem outward (f : I → ℤ → A) (R L b : ℕ) (r : Fin (D+1))
    (hc : r.val ≠ 0) (hs : ∀ k : ℕ, k<L → f inp k ≠ blank) :
    Trace (advance M) (cfg (.scan r) (bare f R) 0 b) L
      (cfg (.scan r) (bare f R) L (b+L)) := by
  induction L with
  | zero => simpa using Trace.nil (step := advance M) (cfg (.scan r) (bare f R) 0 b)
  | succ L ih =>
    exact (ih (fun k hk => hs k (by omega))).trans (.single
      (scanStep D inp aux blank f R L (b+L) r hc (hs L (by omega))))

private theorem turn (f : I → ℤ → A) (R L b : ℕ) (r : Fin (D+1)) (hc : r.val≠0)
    (he : f inp L = blank) :
    advance M (cfg (.scan r) (bare f R) L b) = some (cfg (.back r) (bare f R) L b) := by
  apply slide M inp aux _ _ _ _ _ _ _ (fun _ => .stay)
  · simp [rule,hc,bare,SlotInstall.paint,pick,he]
  · simp [Move.shift]

private theorem backStep (f : I → ℤ → A) (R k b : ℕ) (r : Fin (D+1)) :
    advance M (cfg (.back r) (bare f R) (k+1) b) = some (cfg (.back r) (bare f R) k b) := by
  apply slide M inp aux _ _ _ _ _ _ _ (pick inp aux .left .stay .stay)
  · simp [rule,pick,SlotInstall.atOrigin,bare,SlotInstall.paint]
    omega
  · intro j
    by_cases h : j=inp <;> by_cases h' : j=aux <;> simp_all [pick,Move.shift]

private theorem backward (f : I → ℤ → A) (R L b : ℕ) (r : Fin (D+1)) :
    Trace (advance M) (cfg (.back r) (bare f R) L b) L (cfg (.back r) (bare f R) 0 b) := by
  induction L with
  | zero => exact .nil _
  | succ L ih =>
    simpa only [Nat.add_comm 1 L] using Trace.cons (backStep D inp aux blank f R L b r) ih

private theorem nextPass (f : I → ℤ → A) (R b : ℕ) (r : Fin (D+1)) :
    advance M (cfg (.back r) (bare f R) 0 b) =
      some (cfg (.scan (rewindCount r)) (bare f R) 0 b) := by
  apply slide M inp aux _ _ _ _ _ _ _ (fun _ => .stay)
  · simp [rule,pick,SlotInstall.atOrigin,bare,SlotInstall.paint]
  · simp [Move.shift]

private theorem cycles (f : I → ℤ → A) (R L : ℕ)
    (hs : ∀ k : ℕ, k<L → f inp k ≠ blank) (he : f inp L = blank)
    (remaining : ℕ) (hc : remaining ≤ D) (b : ℕ) :
    Trace (advance M) (cfg (.scan ⟨remaining,by omega⟩) (bare f R) 0 b) (remaining*(2*L+2))
      (cfg (.scan 0) (bare f R) 0 (b+remaining*L)) := by
  induction remaining generalizing b with
  | zero => simpa using Trace.nil (step := advance M) (cfg (.scan 0) (bare f R) 0 b)
  | succ r ih =>
    let v : Fin (D+1) := ⟨r+1,by omega⟩
    have hv : v.val ≠ 0 := Nat.succ_ne_zero _
    have h₁ := outward D inp aux blank f R L b v hv hs
    have h₂ := turn D inp aux blank f R L (b+L) v hv he
    have h₃ := backward D inp aux blank f R L (b+L) v
    have h₄ := nextPass D inp aux blank f R (b+L) v
    dsimp [v,rewindCount] at h₄
    have h := ((((h₁.trans (.single h₂)).trans h₃).trans (.single h₄))).trans
      (ih (by omega) (b+L))
    rw [Nat.succ_mul r (2*L+2), Nat.succ_mul r L]
    rw [show r*(2*L+2)+(2*L+2) = L+1+L+1+r*(2*L+2) by omega,
      show b+(r*L+L)=b+L+r*L by omega]
    exact h

private theorem paintEndpoint (f : I → ℤ → A) (R : ℕ) (hR : 0<R) (ha : inp ≠ aux) :
    advance M (cfg (.scan 0) (bare f R) 0 R) =
      some (cfg .home (SlotScaledBroadcast.seed f R aux) 0 R) := by
  simp only [advance,layout,rule,Fin.val_zero,ite_true, if_true,Option.map_some,Option.some.injEq,
    Config.mk.injEq,true_and]
  funext j
  simp only [atHead,Int.add_zero]
  change (atHead _ _).apply (_,Move.stay) = atHead _ _
  rw [write]
  apply congrArg (fun g => atHead g _)
  funext p
  by_cases hj : j=aux
  · subst j
    by_cases hp : p=(R:ℤ)
    · subst p
      simp [pick,ha.symm,bare,SlotScaledBroadcast.seed,SlotInstall.paint,SlotInstall.writeRight,hR.ne']
    · simp [pick,ha.symm,bare,SlotScaledBroadcast.seed,SlotInstall.paint,hp]
  · by_cases hp : p = pick inp aux (0:ℤ) R 0 j <;> simp [hj,hp,bare,SlotScaledBroadcast.seed,SlotInstall.paint]

private theorem lastStep (f : I → ℤ → A) (R k : ℕ) (ha : inp ≠ aux) :
    advance M (cfg .home (SlotScaledBroadcast.seed f R aux) 0 (k+1)) =
      some (cfg .home (SlotScaledBroadcast.seed f R aux) 0 k) := by
  apply slide M inp aux _ _ _ _ _ _ _ (pick inp aux .stay .left .stay)
  · simp [rule,pick,ha.symm,SlotInstall.atOrigin,SlotScaledBroadcast.seed,SlotInstall.paint]
    omega
  · intro j
    by_cases h : j=inp <;> by_cases h' : j=aux <;> simp_all [pick,Move.shift]

private theorem lastRun (f : I → ℤ → A) (R k : ℕ) (ha : inp ≠ aux) :
    Trace (advance M) (cfg .home (SlotScaledBroadcast.seed f R aux) 0 k) k
      (cfg .home (SlotScaledBroadcast.seed f R aux) 0 0) := by
  induction k with
  | zero => exact .nil _
  | succ k ih =>
    simpa only [Nat.add_comm 1 k] using Trace.cons (lastStep D inp aux blank f R k ha) ih

/-- The full measuring command, including every rewind and both turn ticks of
each scan. The output differs at exactly the positive auxiliary endpoint. -/
theorem run (s : List A) (distinct : inp ≠ aux) (hD : 0<D) (hL : 0 < s.length)
    (clean : blank ∉ s) :
    let f := fun j => (SlotInstall.loaded inp blank s j).view
    let R := D*s.length
    let last := SlotInstall.base (done D) (SlotScaledBroadcast.seed f R aux)
    Trace (advance M) (SlotInstall.base (start D) (SlotInstall.paint f R true false (fun _=>false)))
      (D*(2*s.length+2)+1+D*s.length) last ∧ advance M last = none := by
  let f := fun j => (SlotInstall.loaded inp blank s j).view
  let R := D*s.length
  have c := cycles D inp aux blank f R s.length (fun _ hk => SlotInstall.read_nonblank inp blank s clean hk)
    (SlotInstall.read_end inp blank s) D le_rfl 0
  rw [Nat.zero_add] at c
  have t := (c.trans (.single (paintEndpoint D inp aux blank f R (Nat.mul_pos hD hL) distinct))).trans
    (lastRun D inp aux blank f R R distinct)
  exact ⟨by simpa only [atZero,start,done,bare,f,R] using t, by
    simp [done,advance,rule,SlotInstall.base,SlotScaledBroadcast.seed,SlotInstall.paint,SlotInstall.atOrigin]⟩

end Uniform.SlotScaledRuler

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSlotScaledInstall
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_cursor _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Installing an arbitrary fixed multiple of the input length as a fence -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.SlotScaledInstall
open IntegerMultiplication TM SlotInstall
variable {A I : Type} [DecidableEq I]

theorem time_le (D L : ℕ) (hD : 0<D) : time D L ≤ 20*D*(L+1) := by
  unfold time
  nlinarith only [hD,Nat.zero_le (D*L)]

private theorem plain_eq_scaled {Q : Type} (inp : I) (blank : A) (s : List A) (L : ℕ) (q : Q) :
    (⟨q,plain inp blank s⟩ : Config (Fence.Symbol A) Q I) =
      base q (paint (fun j => (loaded inp blank s j).view) L false false (fun _ => false)) := by
  rw [plain_eq]
  rfl

private theorem marked_eq_scaled {Q : Type} (inp : I) (blank : A) (s : List A) (L : ℕ) (q : Q) :
    base q (paint (fun j => (loaded inp blank s j).view) L false true (fun _ => true)) =
      ⟨q,fun j => Fence.markedTape (-(L : ℤ)) L (loaded inp blank s j)⟩ := by
  apply congrArg (Config.mk q)
  funext j
  apply congrArg (Tape.mk 0)
  funext p
  simp [paint,loaded,Tape.loaded,Fence.bits]

/-- All raw tapes acquire the two fence markers at distance `D*s.length`
from their original heads. The allocator preserves every payload and restores
every head to zero. Its finite controller depends only on `D`. -/
theorem install [DecidableEq A] (D : ℕ) (inp aux : I) (blank : A) (s : List A)
    (distinct : inp ≠ aux) (hD : 0<D) (hL : 0 < s.length) (clean : blank∉s) :
    let L := D*s.length
    let last : Config (Fence.Symbol A) (PC D) I :=
      ⟨done D,fun j => Fence.markedTape (-(L:ℤ)) L (loaded inp blank s j)⟩
    Trace (advance (rule D inp aux blank)) ⟨start D,plain inp blank s⟩ (time D s.length) last ∧
      advance (rule D inp aux blank) last = none := by
  let f := fun j => (loaded inp blank s j).view
  let L := D*s.length
  have hp : 0<L := Nat.mul_pos hD hL
  have o := origin_run f L hp true false false (fun _ => false)
  obtain ⟨r,rh⟩ := SlotScaledRuler.run D inp aux blank s distinct hD hL clean
  obtain ⟨b,bh⟩ := SlotScaledBroadcast.run inp aux distinct f L hp
  have tb := TapeSequence.run _ _ SlotScaledBroadcast.start r rh b bh
  have whole := TapeSequence.run _ _ (.inl (SlotScaledRuler.start D)) o (origin_halt true _) tb.1 tb.2
  have ticks : 1+1+(D*(2*s.length+2)+1+D*s.length+1+(6*L+7)) = time D s.length := by
    dsimp [L,time] <;> ring
  rw [ticks] at whole
  dsimp only
  rw [plain_eq_scaled inp blank s L (start D),←marked_eq_scaled inp blank s L (done D)]
  exact whole

end Uniform.SlotScaledInstall

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSlotScaledDriver
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Packed input and the scaled physical multiplication driver

A fixed positive multiplier sets the reach of the common fence on every
candidate tape. The prelude_ installs it from the packed input before the
geometric scheduler begins.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.IndexedSlot.Source
open IntegerMultiplication TM ScheduleMachine SlotLayout

variable {A Q I : Type}

/-- Width of all the fixed intervals, charged against the input length. -/
theorem scaled_widths (I : Type) [Fintype I] (D n : ℕ) :
    (∑ j : I, (scaledUpper D n j+1-scaledLower D n j).toNat) ≤
      ((4*D+1)*Fintype.card I)*(n+1) := by
  have width (j : I) : (scaledUpper D n j+1-scaledLower D n j).toNat = 2*(D*(2*n+1))+1 := by
    suffices ∀ k : ℕ, ((k : ℤ)+1-(-(k : ℤ))).toNat=2*k+1 from this _
    intro k
    omega
  simp only [width,Finset.sum_const,Finset.card_univ,smul_eq_mul]
  calc
    Fintype.card I*(2*(D*(2*n+1))+1) ≤ Fintype.card I*((4*D+1)*(n+1)) :=
      Nat.mul_le_mul_left _ (by nlinarith)
    _ = _ := by ring

variable (s : Source A Q I) [Fintype I] [DecidableEq I] [DecidableEq A]

open _root_.OAI.Computability.NearSquareRoot.Uniform.IndexedSlot.Source (packed)
open _root_.OAI.Computability.NearSquareRoot.Uniform.IndexedSlot.Source (packed_length)
open _root_.OAI.Computability.NearSquareRoot.Uniform.IndexedSlot.Source (loaded_input)
open _root_.OAI.Computability.NearSquareRoot.Uniform.IndexedSlot.Source (plain_input)

/-- Reach the scheduler's initialized layout, including the origin-stamping
transition, in at most `(40*D+1)*(n+1)` physical transitions. -/
theorem prepare_scaled (D : ℕ) (hD : 0<D) (n : ℕ) (x : Input n)
    (letters : (∀ b, s.bit b ≠ s.blank) ∧ s.sep ≠ s.blank) (distinct : s.idx ≠ s.inp) :
    let d := s.physicalDriver_scaled D
    ∃ t z, t ≤ (40*D+1)*(n+1) ∧
      Trace (advance d.setup) (d.initial n x) t z ∧ advance d.setup z=none ∧
      z.tape = counters d.blank d.mark 0 0 (d.work n x) := by
  let w := packed s n x
  have len : w.length = 2*n+1 := packed_length s n x
  have clean : s.blank ∉ w := by
    simp only [w,packed,List.mem_append,List.mem_map,List.mem_singleton]
    rintro ((⟨b,_,he⟩ | he) | ⟨b,_,he⟩)
    · exact letters.1 b he
    · exact letters.2 he.symm
    · exact letters.1 b he
  obtain ⟨run,stop⟩ := SlotScaledInstall.install D s.inp s.idx s.blank w distinct.symm hD (by omega) clean
  have raw : SlotInstall.loaded s.inp s.blank w = s.input n x := loaded_input s n x
  have plain : SlotInstall.plain s.inp s.blank w = fun j => unmarked (s.input n x j) := plain_input s n x
  rw [plain] at run
  obtain ⟨z,run',stop',ready⟩ := initialize_frame s n x (scaledLower D) (scaledUpper D) distinct _ _ run stop (by
    simp [raw,len,scaledLower,scaledUpper])
  refine ⟨_,z,?_,run',stop',ready⟩
  have k := SlotScaledInstall.time_le D w.length hD
  rw [len] at k
  change SlotScaledInstall.time D w.length+1 ≤ _
  rw [len]
  nlinarith

variable [Finite A]

/-- One fixed search machine for every source that meets the scaled comparison
bounds, with setup, slot overhead and a common space coefficient. -/
theorem physical_implementation_scaled (D : ℕ) (hD : 0<D) {K p : ℕ}
    (runs : s.Runs (scaledLower D) (scaledUpper D) K p) :
    (s.physicalDriver_scaled D).Implements (40*D+1)
      (SlotCost.coefficient I ((4*D+1)*Fintype.card I) 2) 120 K p := by
  have c : s.Comparison (scaledLower D) (scaledUpper D) ((4*D+1)*Fintype.card I) K p :=
    { runs with
      origin := by intro n j; simp [scaledLower,scaledUpper]
      widths := scaled_widths I D }
  exact s.implementation (scaledLower D) (scaledUpper D) c _ _
    (fun n x => s.prepare_scaled D hD n x ⟨fun b => (runs.letters.2.1 b).2,runs.letters.2.2⟩ runs.separate.2.2)

/-- A finite indexed source with a fixed positive fence coefficient realizes
the literal single-machine multiplication specification. -/
theorem uniformMultiplicationSpec_scaled [Finite Q] (D : ℕ) (hD : 0<D) {K p : ℕ}
    (runs : s.Runs (scaledLower D) (scaledUpper D) K p) : UniformMultiplicationSpec :=
  (s.physicalDriver_scaled D).uniformMultiplicationSpec (s.physical_implementation_scaled D hD runs)

end Uniform.IndexedSlot.Source

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorIndexed
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Literal raw multiplication inputs for the generated candidate interpreter -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorInputRun
open IntegerMultiplication TM Universal Turing.ToPartrec Turing.PartrecToTM2
open Uniform.IndexedSlot
open scoped Classical
noncomputable section
variable {A I : Type} {M : ℕ}

theorem data_loaded (blank : A) (s : List A) :
    dataCell (I := I) (Tape.loaded blank s) = Tape.loaded (.inl blank) (s.map Sum.inl) := by
  simp only [dataCell,Tape.loaded,Tape.mk.injEq,true_and]
  funext k
  cases k with
  | negSucc => rfl
  | ofNat i => simp only [List.getElem?_map]; cases s[i]? <;> rfl

theorem indexed_initial [Finite A] [Fintype I] [DecidableEq I]
    (c : Code) (enum : Tag A I ≃ Fin (M+1))
    (inp out : I) (blank sep : A) (bit : Bool → A) (decode : A → Option Bool)
    (n : ℕ) (x : ScheduleMachine.Input n) (j : ℕ) :
    (indexedSource c enum inp out blank sep bit decode).candidate n x j =
      initial blank (.inr .origin) c 0 j
        (packed inp blank sep bit (ScheduleMachine.xbits x) (ScheduleMachine.ybits x)) := by
  apply congrArg (Config.mk _)
  funext i
  rcases i with ⟨⟩ | (k | (i | b))
  · change (⟨0,fun p => if ((RoundExpose.word j 0).view p).isSome then
        Sum.inr Tag.origin else Sum.inl blank⟩ : Tape (Letter A I)) =
        Generator.Input.source (.inl blank) (.inr .origin) 0 j
    simp only [Generator.Input.source,Tape.loaded,RoundExpose.word,Tape.mk.injEq,true_and,zero_add]
    funext p
    cases p with
    | negSucc k => simp
    | ofNat k =>
      simp [List.getElem?_replicate]
      split <;> simp_all
  · cases k <;> apply congrArg (Tape.mk 0) <;> funext p <;> cases p <;>
      simp [indexedSource,dataIndex,Tape.loaded,GeneratorPipeline.source,
        Generator.inputTapes,Generator.stored,K'.elim,Turing.PartrecToTM2.trList]
  · change (if dataIndex i = Sum.inl () then _ else
      (initialConfig _ (dataIndex inp) _ _ _ _ _).tape (dataIndex i)) =
        dataCell (packed inp blank sep bit _ _ i)
    simp only [dataIndex,reduceCtorEq,ite_false, if_false,packed,initialConfig]
    rw [data_loaded]
    by_cases h : i=inp <;> simp_all [indexedSource,Function.comp_def]
  · apply congrArg (Tape.mk 0)
    funext p
    cases p <;> simp [indexedSource,dataIndex,Tape.loaded]

end
end GeneratorInputRun

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleUniversalReflect
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_cursor _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Divergence of a candidate on the generated finite-ROM interpreter -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Universal
open IntegerMultiplication TM

/-- A side change marks each simulated transition, so its physical duration is positive. -/
theorem interpret_trace_lower {A I : Type} [Finite A] [Finite I] {m : ℕ}
    (blank : A) (machine : Rule A (Fin m) I) (rs : List (I → A)) (complete : ∀ r, r ∈ rs)
    {x z : Config A (Fin m) I} {t : ℕ} (run : Trace (advance machine) x t z) (side : Bool) :
    ∃ u side', t ≤ u ∧ Trace (advance (rule blank)) (ready machine rs side x) u (ready machine rs side' z) := by
  induction run generalizing side with
  | nil => exact ⟨0,side,le_rfl,.nil _⟩
  | @cons x y z n step _ ih =>
    obtain ⟨v,_,hop⟩ := interpret_step blank machine rs complete step side
    have pos : 0 < v := by
      by_contra! he
      obtain rfl : v = 0 := by omega
      have eq := trace_endpoint_unique (Trace.nil (ready machine rs side x)) hop
      have diff := congrArg (fun w : Config (Letter A I) PC (Index I) => w.pc.1) eq
      change side = !side at diff
      cases side <;> contradiction
    obtain ⟨u,s,hu,tail⟩ := ih (!side)
    exact ⟨v+u,s,by omega,hop.trans tail⟩

/-- Every finite candidate prefix persists through data normalization and the
one-time finite installation. -/
theorem Loader.install_forever {A I : Type} [Finite A] [Fintype I] {m : ℕ} (hm : 0 < m)
    (blank : A) (machine : Rule A (Fin m) I) (rs : List (I → A)) (complete : ∀ r, r ∈ rs)
    (d : I → Tape A) (forever : RunsForever machine ⟨⟨0,hm⟩,d⟩) :
    let code := program machine rs
    RunsForever (installAndRun blank) (TapeSequence.relabel Sum.inl (initial blank code d)) := by
  let code := program machine rs
  dsimp only
  intro n
  obtain ⟨z,run⟩ := forever n
  obtain ⟨u,side,hu,walk⟩ := interpret_trace_lower blank machine rs complete run false
  have start : Universal.ready machine rs false ⟨⟨0,hm⟩,d⟩ =
      normalize (loadedConf blank code d false .seek 1 0) := by
    simp [Universal.ready, normalize_loaded,code]
  rw [start] at walk
  obtain ⟨w,hw,_⟩ := pull_trace walk
  have mount : (⟨(false,.seek),(Loader.ready blank code d).tape⟩ :
      Config (Letter A I) PC (Index I)) = loadedConf blank code d false .seek 1 0 := by
    rw [ready_tapes]
    rfl
  rw [← mount] at hw
  have first := TapeSequence.first_trace Loader.rule (Universal.rule blank) (false,.seek)
    (load_program blank machine rs d).1
  have hand := Trace.single (TapeSequence.handoff Loader.rule (Universal.rule blank) (false,.seek)
    (c := Loader.ready blank code d) (by rfl))
  have last := TapeSequence.second_trace Loader.rule (Universal.rule blank) (false,.seek) hw
  obtain ⟨c,shorter,_⟩ := trace_split ((first.trans hand).trans last)
    (show n ≤ 2*code.length+2+1+u by omega)
  exact ⟨c,shorter⟩

/-- A nonterminating numbered candidate remains nonterminating on the common loader. -/
theorem Reindex.install_numbered_forever {A Q I : Type} [Finite A] [Fintype I] {m : ℕ}
    (enum : Q ≃ Fin m) (entry : Q) (blank : A) (candidate : Rule A Q I)
    (reads : List (I → A)) (complete : ∀ r, r ∈ reads) (d : I → Tape A)
    (forever : RunsForever candidate ⟨entry,d⟩) :
    let code := encode enum entry candidate reads
    RunsForever (Loader.installAndRun blank) (TapeSequence.relabel Sum.inl (Loader.initial blank code d)) := by
  let e := numbering enum entry
  have hm := Nat.zero_lt_of_lt (enum entry).isLt
  apply Loader.install_forever hm blank (Reindex.rule e candidate) reads complete d
  have start : TapeSequence.relabel e (⟨entry,d⟩ : Config A Q I) =
      (⟨⟨0,hm⟩,d⟩ : Config A (Fin m) I) := by simp [e,TapeSequence.relabel]
  rw [←start]
  intro t
  obtain ⟨z,hr⟩ := forever t
  exact ⟨_,trace e candidate hr⟩

end Universal

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorCandidate
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The literal unary executor of an effective family of staged candidate programs -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorInputRun
open IntegerMultiplication TM Universal Turing.ToPartrec Turing.PartrecToTM2 ScheduleMachine
open Uniform.IndexedSlot
open scoped Classical
noncomputable section
variable {A I : Type} {M : ℕ}

theorem Programs.generate [Finite A] [Fintype I] [DecidableEq I]
    (f : Programs A I) (p : Ports A I) (enum : Tag A I ≃ Fin (M+1))
    (eff : Computable (fun i => GeneratorPipeline.symbolWord enum (f.code i))) :
    ∃ c : Code, ∀ i, ∃ E > 0, Adapts f p (p.source c enum) i E := by
  obtain ⟨c,hc⟩ := Generator.exists_unary_list_code _ eff
  refine ⟨c,fun i => ?_⟩
  have code := Part.eq_some_iff.mp (hc i)
  obtain ⟨C,hC,sim⟩ := GeneratorPipeline.run_numbered_sharp p.blank c enum
    (Generator.unaryInput i) (f.stateNumber i) (f.entry i) (f.machine i) f.reads f.complete code
  let E := C+8*i+24+2*(Fintype.card I+7)
  refine ⟨E,by dsimp [E]; omega,?_,?_⟩
  · intro n x t S y run halt space
    obtain ⟨s,z,ht,tr,stop,data,cells⟩ := sim (p.bank n x) run halt space
    obtain ⟨hr,hs,hv⟩ := GeneratorInputRun.run p.blank (.inr .origin) (by simp) c enum
      0 i (p.bank n x) tr stop cells
    have init := indexed_initial c enum p.inp p.out p.blank p.sep p.bit p.decode n x i
    change (p.source c enum).candidate n x i =
      initial p.blank (.inr .origin) c 0 i (p.bank n x) at init
    rw [init]
    refine ⟨_,_,?_,hr,hs,data p.out,?_⟩
    · calc
        2*i+5+s+1 ≤ (2*i+6)+C*(t+1) := by omega
        _ ≤ E*(t+1) := by dsimp [E] <;> nlinarith
    · obtain ⟨cells',card,contains⟩ := hv
      exact ⟨cells',card.trans (by dsimp [E]; omega),contains⟩
  · intro n x infinite
    have live := Reindex.install_numbered_forever (f.stateNumber i) (f.entry i) p.blank
      (f.machine i) f.reads f.complete (p.bank n x) infinite
    have gen := GeneratorPipeline.runsForever_of_loader p.blank c enum (Generator.unaryInput i)
      (f.code i) code (p.bank n x) live
    have init := indexed_initial c enum p.inp p.out p.blank p.sep p.bit p.decode n x i
    change (p.source c enum).candidate n x i =
      initial p.blank (.inr .origin) c 0 i (p.bank n x) at init
    rw [init]
    exact runsForever_of_pipeline p.blank (.inr .origin) (by simp) c enum 0 i (p.bank n x) gen

end
end GeneratorInputRun

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorRace
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A single literal multitape multiplier from effective staged candidates -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorInputRun
open IntegerMultiplication TM Universal ScheduleMachine Filter Uniform.IndexedSlot
open scoped Classical
noncomputable section
variable {A I : Type} {M : ℕ}

theorem whole_data {blank : A} {w : List A} {T : Tape A} (h : whole blank w T) :
    whole (.inl blank) (w.map Sum.inl) (dataCell (I := I) T) := by
  unfold whole
  rw [←data_loaded]
  funext j
  exact congrArg Sum.inl (congrFun h j)

private theorem finite_space [Fintype I] {Q : Type} (m : Rule A Q I) (x : Config A Q I) (t : ℕ) :
    ∃ S, VisitsAtMost m x t S := by
  apply Exists.intro _ (visitsAtMost_of_tape_fences (fun i => (x.tape i).pos-t)
    (fun i => (x.tape i).pos+t) ?_)
  intro k hk z tr i
  have dis := head_excursion tr i
  omega

private theorem fence_of_cover {B Q J : Type} [Fintype J] [DecidableEq J]
    {s : Source B Q J} {n : ℕ} {x : Input n} {i t S L : ℕ} {y}
    (run : Trace (advance s.m) (s.candidate n x i) t y)
    (cover : VisitsAtMost s.m (s.candidate n x i) t S) (hs : S ≤ L*(2*n+1)) :
    FencedRun s.m (Source.scaledLower L n) (Source.scaledUpper L n) (s.candidate n x i) t y := by
  refine ⟨run,fun u hu z hz j => ?_⟩
  have rad := Uniform.radius_of_visits cover hu hz j
  have origin := Uniform.SlotLayout.raw_origins s.start (s.input n x) s.idx s.blank s.unary
    (s.input_origins n x) i j
  change ((s.candidate n x i).tape j).pos = 0 at origin
  rw [origin] at rad
  dsimp only [Source.scaledLower,Source.scaledUpper]
  omega

/-- All fixed generator costs and distinct-cell overheads are absorbed outside the
comparison quantifiers. The physical scheduler starts every trial on a common absolute fence. -/
theorem Programs.uniformMultiplicationSpec_q684_oai [Finite A] [Fintype I] [DecidableEq I] [DecidableEq A]
    (f : Programs A I) (p : Ports A I) (enum : Tag A I ≃ Fin (M+1))
    (eff : Computable (fun i => GeneratorPipeline.symbolWord enum (f.code i)))
    {D K b : ℕ} (runs : f.Comparisons p D K b) : UniformMultiplicationSpec := by
  classical
  obtain ⟨c,build⟩ := f.generate p enum eff
  choose E _ adapt using build
  let s := p.source c enum
  let L := D+E 0+1
  let : Finite (GeneratorPipeline.Control c M) := GeneratorPipeline.finite_control c M
  apply s.uniformMultiplicationSpec_scaled L (by dsimp [L]; omega) (K := E 0*K) (p := b)
  constructor
  · refine ⟨fun _ _ eq => p.letters.1 (Sum.inl.inj eq),fun d => ?_,?_⟩
    · exact ⟨fun eq => (p.letters.2.1 d).1 (Sum.inl.inj eq),fun eq => (p.letters.2.1 d).2 (Sum.inl.inj eq)⟩
    · exact fun eq => p.letters.2.2 (Sum.inl.inj eq)
  · refine ⟨by simp [s,Ports.source,indexedSource,dataIndex],?_,by simp [s,Ports.source,indexedSource,dataIndex]⟩
    simpa [s,Ports.source,indexedSource,dataIndex] using p.distinct
  · exact p.decoding
  · intro n x i u y ran stop
    by_cases hit : ∃ t z, Trace (advance (f.machine i)) (f.start p i n x) t z ∧ advance (f.machine i) z = none
    · obtain ⟨t,z,tr,hz⟩ := hit
      obtain ⟨S,vis⟩ := finite_space (f.machine i) (f.start p i n x) t
      obtain ⟨_,a,_,ra,ha,output,_⟩ := (adapt i).execute n x tr hz vis
      obtain ⟨bits,ok,hw⟩ := runs.sound i n x tr hz
      rw [(halting_trace_unique ran stop ra ha).2]
      refine ⟨bits,ok,?_⟩
      change whole (.inl p.blank) (bits.map fun b => .inl (p.bit b)) (a.tape (p.source c enum).out)
      rw [output]
      simpa only [List.map_map, Function.comp_def] using (whole_data (I := I) hw)
    · exact ((runsForever_iff _ _).mp ((adapt i).forever n x ((runsForever_iff _ _).mpr hit)) ⟨u,y,ran,stop⟩).elim
  · intro n x
    obtain ⟨t,⟨z,tr,stop,space⟩,ht⟩ := runs.fallback n x
    obtain ⟨u,a,hu,ra,ha,_,hv⟩ := (adapt 0).execute n x tr stop space
    refine ⟨u,a,fence_of_cover ra hv (by dsimp [L] <;> nlinarith),ha,?_⟩
    simpa only [← Nat.mul_assoc] using hu.trans (Nat.mul_le_mul_left (E 0) ht)
  · intro j
    obtain ⟨i,H,hH,good⟩ := runs.fast j
    refine ⟨i,(E i : ℝ)*H,by positivity,?_⟩
    filter_upwards [good,eventually_ge_atTop (E i)] with n hn large
    intro x
    obtain ⟨t,⟨z,tr,stop,space⟩,ht⟩ := hn x
    obtain ⟨u,a,hu,ra,ha,_,hv⟩ := (adapt i).execute n x tr stop space
    refine ⟨u,a,fence_of_cover ra hv (by dsimp [L] <;> nlinarith),ha,?_⟩
    have hreal : ((u+1 : ℕ) : ℝ) ≤ (E i : ℝ) * ((t+1 : ℕ) : ℝ) := by exact_mod_cast hu
    calc
      _ ≤ _ := hreal
      _ ≤ (E i : ℝ)*(H*n*logScale n^((1:ℝ)/2+1/(j+2:ℝ))) := mul_le_mul_of_nonneg_left ht (by positivity)
      _ = _ := by ring

end
end GeneratorInputRun

end NearSquareRoot
end Computability
end OAI
end

theorem solution : type_of% @OAI.Computability.NearSquareRoot.GeneratorInputRun.Programs.uniformMultiplicationSpec_q684_oai := @OAI.Computability.NearSquareRoot.GeneratorInputRun.Programs.uniformMultiplicationSpec_q684_oai
