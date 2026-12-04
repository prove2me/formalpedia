-- Prove2me | solution 1 for OAI.Computability.NearSquareRoot.FixedPoint.preparedSynchronizedPhasePass_q684
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-04T05:01:18.472483+00:00
-- url     : https://prove2.me/submissions/2a6a84cb-e374-41b8-96ab-1b5d80ae834b

import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.PEquiv
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Rat.Star
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Circulant
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Iterate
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
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.Basic
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_9f.hex_87.Def_OAIIntMulTapeModel
import Definitions.hex_b1.hex_59.Def_OAIIntMulTapes
import Definitions.hex_63.hex_0a.Def_OAIQ684E000
import Definitions.hex_cb.hex_9c.Def_OAIQ684E001
import Definitions.hex_18.hex_58.Def_OAIQ684E002
import Definitions.hex_6b.hex_98.Def_OAIQ684E003
import Definitions.hex_78.hex_47.Def_OAIQ684E008
import Definitions.hex_3c.hex_29.Def_OAIQ684N025

section
-- module Solutions.OAIQ684N.NearSquareRoot_BoundedProductRight
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_cons _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_count _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_map _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_nil _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_send _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Space-certified operations on two encoded fields

A call on the second field parks the first on a work register, runs on the
exposed second field, then restores the first. The two moves scan only the
first field. The caller can have parked data on all the work registers.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Space

open IntegerMultiplication IntegerMultiplication.Code

namespace BoundedTask

/-- Exchange the two subtrees, with linear time and live space in their combined
size. The P192 program moves both subtrees through its work registers. -/
theorem swap {I : Type*} (f g : I → Tree) :
    BoundedTask (fun i => (f i).count + (g i).count) (fun i => (f i).count + (g i).count)
      (fun i => .fork (f i) (g i)) (fun i => .fork (g i) (f i)) := by
  apply (of_time (Task.exchange f g)).bound 1 2
  · intro i
    simp
  · intro i
    simp [Tree.count]
    omega

end BoundedTask

end Space

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_BoundedProgramCompile
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_pop _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_push _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_skip _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.pc_size _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_zero _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_zero _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_size _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Live stack heights in the compiled structured program

The data registers and the compiler's return-address stack are separate stacks.
Their heights are therefore combined by a maximum. Each bound holds at every
prefix of the actual execution, including the two administrative steps of a join.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Space

open IntegerMultiplication IntegerMultiplication.Prog Schoolbook

open _root_.OAI.Computability.IntegerMultiplication.Prog (pc)
open _root_.OAI.Computability.IntegerMultiplication.Prog (ix)
open _root_.OAI.Computability.IntegerMultiplication.Prog (next)
open _root_.OAI.Computability.IntegerMultiplication.Prog (next_do)
open _root_.OAI.Computability.IntegerMultiplication.Prog (ret_step)
open _root_.OAI.Computability.IntegerMultiplication.Prog (pc_good)
open _root_.OAI.Computability.IntegerMultiplication.Prog (touched_mem)
open _root_.OAI.Computability.IntegerMultiplication.Prog (update)
open _root_.OAI.Computability.NearSquareRoot.Schoolbook (stack_growth)

private theorem one_segment {A Q I : Type} {m : SM.Rule A Q I} {x y : SM.Config A Q I}
    {B : ℕ} (run : Trace (SM.advance m) x 1 y) (hx : ∀ i, (x.stack i).length ≤ B)
    (hy : ∀ i, (y.stack i).length ≤ B) : Segment m x 1 y B := by
  refine ⟨run, fun {j u} hj sub i => ?_⟩
  rcases show j = 0 ∨ j = 1 by omega with rfl | rfl
  · rw [trace_endpoint_unique sub (.nil x)]
    exact hx i
  · rw [trace_endpoint_unique sub run]
    exact hy i

private theorem prepend {A Q I : Type} {m : SM.Rule A Q I} {x y z : SM.Config A Q I}
    {n B : ℕ} (step : SM.advance m x = some y) (hx : ∀ i, (x.stack i).length ≤ B)
    (tail : Segment m y n z B) : Segment m x (1 + n) z B :=
  (one_segment (Trace.single step) hx (tail.height (Nat.zero_le _) (.nil y))).trans tail

variable {A : Type} [Fintype A] (U : List (Loc A))

omit [Fintype A] in
private theorem machine_height (q : Pc U) (r : Reg A) (k : List (Ptr U))
    {cap B : ℕ} (data : ∀ i, (r i).length ≤ cap) (hc : cap ≤ B) (hk : k.length ≤ B) :
    ∀ i, ((machine U q r k).stack i).length ≤ B := by
  intro i
  cases i with
  | none => simpa only [machine, List.length_map] using hk
  | some j => simpa only [machine, List.length_map] using (data j.val).trans hc

private theorem primitive {cap depth : ℕ} {Γ : Scope A} {c : Prog A} {r s : Reg A}
    (run : Prog.Run Γ c r 1 s) (start : ∀ i, (r i).length ≤ cap) (stop : ∀ i, (s i).length ≤ cap)
    (hg : Good U Γ c) (ha : Above U Γ) (k : List (Ptr U)) :
    Segment (compile U) (machine U (pc U Γ c) r k) 1 (machine U none s k)
      (max cap (k.length + depth)) :=
  one_segment (run.compile_ok U hg ha k)
    (machine_height U _ _ _ start (Nat.le_max_left ..) (by omega))
    (machine_height U _ _ _ stop (Nat.le_max_left ..) (by omega))

private theorem compile_segment_aux {cap depth : ℕ} {Γ : Scope A} {c : Prog A}
    {r s : Reg A} {n : ℕ} (h : BoundedRun cap depth Γ c r n s)
    (hg : Good U Γ c) (ha : Above U Γ) (k : List (Ptr U)) :
    Segment (compile U) (machine U (pc U Γ c) r k) n (machine U none s k)
      (max cap (k.length + depth)) := by
  classical
  induction h generalizing k with
  | @clock depth Γ c r n s run data ret =>
    refine ⟨run.compile_ok U hg ha k, fun {j u} hj sub i => ?_⟩
    have growth := stack_growth sub i
    cases i with
    | none =>
      simp only [machine, List.length_map] at growth
      exact growth.trans ((Nat.add_le_add_left (hj.trans ret) _).trans (Nat.le_max_right ..))
    | some l =>
      simp only [machine, List.length_map] at growth
      exact growth.trans (((Nat.add_le_add_left hj _).trans (data l.val)).trans (Nat.le_max_left ..))
  | pass data => exact primitive U .pass data data hg ha k
  | @pop depth Γ i r data =>
    apply primitive U .pop data _ hg ha k
    intro j
    by_cases eq : j = i
    · subst j
      simp only [Function.update_self, List.length_tail]
      have := data i
      omega
    · simpa only [Function.update_of_ne eq] using data j
  | @push depth Γ i v r data =>
    exact primitive U .push (BoundedRun.start (BoundedRun.push (depth := depth) (Γ := Γ) data)) data hg ha k
  | @look depth Γ i f r n s child ih =>
    have hchild (o : Option A) : Good U Γ (f o) := by
      intro l hl
      apply hg
      rw [sites]
      exact List.mem_cons.mpr (Or.inr (List.mem_flatMap.mpr ⟨o, mem_options o, hl⟩))
    apply prepend (y := machine U (pc U Γ (f (r i).head?)) r k)
    · rw [pc_good U hg]
      apply next U
      have hi := touched_mem U Γ (.look i f) (hg (sites_self _ _))
      change i ∈ used U at hi
      have e := ix_val U i hi
      dsimp [compile, machine, SM.tops]
      cases hlist : r i <;> simp [e, hlist]
    · exact machine_height U _ _ _ child.start (Nat.le_max_left ..) (by omega)
    · exact ih (hchild _) ha k
  | @join depth leftDepth Γ c d r n s m t left right reserve ih jh =>
    have hc : Good U Γ c := by
      intro l hl
      apply hg
      rw [sites]
      simp [hl]
    have hd : Good U Γ d := by
      intro l hl
      apply hg
      rw [sites]
      simp [hl]
    let p : Ptr U := ⟨(Γ,d), hd (sites_self _ _)⟩
    have ep : pc U Γ d = some p := pc_good U hd
    have first := (ih hc ha (p :: k)).mono (H' := max cap (k.length + depth)) (by
      simp only [List.length_cons]
      omega)
    have last := jh hd ha k
    have enter : SM.advance (compile U) (machine U (pc U Γ (.join c d)) r k) =
        some (machine U (pc U Γ c) r (p :: k)) := by
      rw [pc_good U hg]
      apply next_do U _ _ _ _ k (p::k) none (.push (.inr p)) (g := compile U)
      · dsimp [compile, machine, SM.tops]
        rw [ep]
        rfl
      · intro l
        cases l <;> simp [machine, update, SM.Action.perform, Function.update_of_ne]
    have front := prepend enter (machine_height U _ _ _ left.start (Nat.le_max_left ..) (by omega)) first
    have ret := one_segment (Trace.single (ret_step U s p k)) (first.height (by rfl) first.run)
      (machine_height U _ _ _ right.start (Nat.le_max_left ..) (by omega))
    rw [ep] at last
    exact (front.trans ret).trans last
  | @tie depth Γ c r n s child ih =>
    have hc : Good U (c :: Γ) c := by
      intro l hl
      apply hg
      rw [sites]
      simp [hl]
    have he : Above U (c :: Γ) := by
      intro i a hlookup
      cases i with
      | zero =>
        obtain rfl : c = a := by simpa using hlookup
        exact hc
      | succ j => simpa using ha j a (by simpa using hlookup)
    apply prepend (tail := ih hc he k)
    · rw [pc_good U hg]
      exact next U _ _ _ _ rfl
    · exact machine_height U _ _ _ child.start (Nat.le_max_left ..) (by omega)
  | @again depth Γ i c r n s lookup child ih =>
    have above : Above U (Γ.drop i) := by
      intro j d e
      simp only [List.getElem?_drop] at e
      simpa [List.drop_drop, add_comm] using ha _ _ e
    apply prepend (tail := ih (ha _ _ lookup) above k)
    · rw [pc_good U hg]
      apply next U
      simp [compile, lookup]
    · exact machine_height U _ _ _ child.start (Nat.le_max_left ..) (by omega)

/-- Compile a space-certified run in any enclosing compilation unit, with an
arbitrary incoming return stack. The cap counts the heights of compiler stacks
after each transition, including both endpoints. -/
theorem BoundedRun.compile_segment {cap depth : ℕ} {Γ : Scope A} {c : Prog A}
    {r s : Reg A} {n : ℕ} (h : BoundedRun cap depth Γ c r n s)
    (hg : Good U Γ c) (ha : Above U Γ) (k : List (Ptr U)) :
    Segment (compile U) (machine U (some ⟨(Γ,c), hg (sites_self c Γ)⟩) r k) n
      (machine U none s k) (max cap (k.length + depth)) := by
  simpa only [pc_good U hg] using compile_segment_aux U h hg ha k

/-- Release one closed program to one fixed deterministic finite multitape machine.
The clock includes every step of the final physical output copy. The
visited-cell constant is independent of the input, time, and space certificates. -/
theorem bounded_release_indexed {A : Type} [Fintype A] (p : Prog A) :
    let I := Option (Ix (sites [] p))
    ∃ (X Q : Type) (_ : Finite X) (_ : Finite Q) (_ : Finite I)
      (sym : A → X) (blank : X) (inp out : I) (start : Q) (m : TM.Rule X Q I) (K : ℕ),
      Function.Injective sym ∧ (∀ a, sym a ≠ blank) ∧ inp ≠ out ∧
      ∀ (input : List A) (r : Reg A) (n cap depth : ℕ),
        BoundedRun cap depth [] p (fun i => if i = 0 then input else []) n r →
        ∃ (load : I → TM.Tape X) (done : TM.Config X Q I),
          load inp = TM.Tape.loaded blank (input.map sym) ∧
          (∀ i, i ≠ inp → load i = TM.Tape.loaded blank []) ∧
          Trace (TM.advance m) ⟨start, load⟩ (2 * n + 1 + (r 0).length) done ∧
          TM.advance m done = none ∧ TM.whole blank ((r 0).map sym) (done.tape out) ∧
          VisitsAtMost m ⟨start, load⟩ (2 * n + 1 + (r 0).length)
            (K * (4 * max cap depth + 5)) := by
  classical
  let area := sites [] p
  let : Fintype (Ptr area) := Fintype.subtype area.toFinset (by simp)
  let : Fintype (Idx area) := Fintype.subtype (used area).toFinset (by simp)
  have good : Good area [] p := fun _ h => h
  let entry : Pc area := some ⟨([],p), good (sites_self p [])⟩
  let zeroReg : Ix area := some (ix area 0)
  have hz := ix_val area 0 (by simp [used])
  refine ⟨Option (Sym area), Option (SM.PC (Sym area) (Pc area) (Ix area)),
    inferInstance, inferInstance, inferInstance, fun a => some (.inl a), none, some zeroReg,
    none, some (Sum.inl entry), SM.complete zeroReg (compile area), Fintype.card (Option (Ix area)),
    fun a b e => by simpa using e, by simp, by simp, ?_⟩
  intro input r n cap depth run
  have seg := run.compile_segment area good (fun i => by simp) []
  change Segment (compile area) (machine area entry _ []) n (machine area none r [])
    (max cap (([] : List (Ptr area)).length + depth)) at seg
  have origin : machine area entry (fun i => if i = 0 then input else []) [] =
      SM.origin entry zeroReg (input.map Sum.inl) := by
    unfold machine SM.origin
    congr 1
    funext l
    cases l with
    | none => simp [zeroReg]
    | some j =>
      by_cases h : j = ix area 0
      · subst j
        simp [hz, zeroReg]
      · have hj : j.val ≠ 0 := fun e => h (Subtype.ext (e.trans hz.symm))
        simp [hj, h, zeroReg]
  rw [origin] at seg
  simp only [List.length_nil, Nat.zero_add] at seg
  have halted : SM.advance (compile area) (machine area none r []) = none := rfl
  obtain ⟨done, execution, stopped, written, visits⟩ :=
    complete_run_space (k := zeroReg) seg.run halted seg.height
  have contents : (machine area none r []).stack zeroReg = (r 0).map Sum.inl := by
    simp [machine, zeroReg, hz]
  rw [contents, List.length_map] at execution visits
  rw [contents, List.map_map] at written
  refine ⟨fun i => if i = some zeroReg then TM.Tape.loaded none ((input.map Sum.inl).map some)
      else TM.Tape.loaded none [], done, ?_, ?_, execution, stopped, written, visits⟩
  · simp [Function.comp_def]
  · intro i h
    simp [h]

/-- Existential tape-index form of the physical release. -/
theorem bounded_release {A : Type} [Fintype A] (p : Prog A) :
    ∃ (X Q I : Type) (_ : Finite X) (_ : Finite Q) (_ : Finite I)
      (sym : A → X) (blank : X) (inp out : I) (start : Q) (m : TM.Rule X Q I) (K : ℕ),
      Function.Injective sym ∧ (∀ a, sym a ≠ blank) ∧ inp ≠ out ∧
      ∀ (input : List A) (r : Reg A) (n cap depth : ℕ),
        BoundedRun cap depth [] p (fun i => if i = 0 then input else []) n r →
        ∃ (load : I → TM.Tape X) (done : TM.Config X Q I),
          load inp = TM.Tape.loaded blank (input.map sym) ∧
          (∀ i, i ≠ inp → load i = TM.Tape.loaded blank []) ∧
          Trace (TM.advance m) ⟨start, load⟩ (2 * n + 1 + (r 0).length) done ∧
          TM.advance m done = none ∧ TM.whole blank ((r 0).map sym) (done.tape out) ∧
          VisitsAtMost m ⟨start, load⟩ (2 * n + 1 + (r 0).length)
            (K * (4 * max cap depth + 5)) := by
  obtain ⟨X,Q,hX,hQ,hI,sym,blank,inp,out,start,m,K,proof⟩ := bounded_release_indexed p
  exact ⟨X,Q,Option (Ix (sites [] p)),hX,hQ,hI,sym,blank,inp,out,start,m,K,proof⟩

end Space

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_BoxRank
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Mixed-radix rank of a slowest-axis-first traversal -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BoxRank

private theorem prefix_last {n : ℕ} (rad : Fin (n + 1) → ℕ) :
    CRT.«prefix» rad (Fin.last n) = ∏ i : Fin n, rad i.castSucc := by
  classical
  have h : (Finset.univ : Finset (Fin n)).map Fin.castSuccEmb = Finset.Iio (Fin.last n) := by
    ext j
    cases j using Fin.lastCases with
    | last => simp [Finset.mem_map]
    | cast i => simp [Finset.mem_map]
  rw [CRT.«prefix», ← h, Finset.prod_map]
  rfl

private theorem prefix_castSucc {n : ℕ} (rad : Fin (n + 1) → ℕ) (i : Fin n) :
    CRT.«prefix» rad i.castSucc = CRT.«prefix» (fun j : Fin n => rad j.castSucc) i := by
  unfold CRT.«prefix»
  rw [← Fin.map_castSuccEmb_Iio, Finset.prod_map]
  rfl

theorem position_ofFn_rev {d : ℕ} (rad t : Fin d → ℕ) :
    position (List.ofFn rad).reverse (List.ofFn t).reverse = CRT.rank rad t := by
  induction d with
  | zero => simp [position, CRT.rank]
  | succ n ih =>
    rw [List.ofFn_succ' rad, List.ofFn_succ' t]
    simp only [List.concat_eq_append, List.reverse_append, List.reverse_singleton,
      List.singleton_append, position, List.prod_reverse, Fin.prod_ofFn, ih]
    conv_rhs => rw [CRT.rank, Fin.sum_univ_castSucc, prefix_last]
    simp only [prefix_castSucc, CRT.rank]
    ring

end BoxRank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CartesianSize
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateOption _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateProd _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateSum _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Encoded volumes of Cartesian-product rows

Replicating the right input and then storing all pairs costs one copy of
each encoded entry for every choice in the other input.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Cartesian

open IntegerMultiplication.Code

variable {X Y : Type*} [Codec X] [Codec Y]

/-- Encoded size of all pairs in a row with fixed first entry. -/
theorem size_pair_row (x : X) (r : List Y) :
    size (r.map fun y => (x, y)) = size r + r.length * (size x + 1) := by
  induction r with
  | nil => simp
  | cons y r ih => simp [ih, Nat.add_mul]; omega

/-- The intermediate rows, their individual processing budgets, and the list
of output rows fit within three times the Cartesian traversal budget. -/
theorem cartesian_row_budget (l : List X) (r : List Y) :
    size (l.map fun x => (x, r)) +
      costSum (fun z : X × List Y => (z.2.length + 1) * size z.1 + size z.2)
        (l.map fun x => (x, r)) +
      size (l.map fun x => r.map fun y => (x, y)) ≤
      3 * (size l * (r.length + 1) + size r * (l.length + 1) + 1) := by
  induction l with
  | nil => simp; omega
  | cons x l ih =>
    simp only [List.map_cons, costSum_cons, size_cons, size_prod, size_pair_row,
      List.length_cons]
    nlinarith

end Cartesian

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshRelease
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Releasing a space-bounded tree program to a fixed tape machine

The final copy from the return stack to a distinct output tape takes one step
per output letter. The space limit comes from the peak compiler-stack heights
throughout the execution and covers the copy as well.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Space.BoundedTask

open IntegerMultiplication IntegerMultiplication.Code PhysicalWalsh

/-- The program runs with the certified stack-space bound at every prefix.
The Turing-machine clock includes draining the full result to the output tape. -/
theorem release {X : Type*} {time space : X → ℕ} {input output : X → Tree}
    (h : BoundedTask time space input output) : TapeTask time space input output := by
  obtain ⟨p,C,hp⟩ := h
  obtain ⟨A,Q,I,hA,hQ,hI,sym,blank,inp,out,start,m,K,inj,nonblank,io,exec⟩ := bounded_release p
  let D := max (2*C+1) (K*(4*C+5))
  refine ⟨D,A,Q,I,hA,hQ,hI,sym,blank,inp,out,start,m,inj,nonblank,io,fun x => ?_⟩
  obtain ⟨n,hn,run⟩ := hp x [] (fun _ => []) 0 (by intro j; rfl)
  simp only [Nat.zero_add, Schoolbook.letters_pile_empty] at run
  obtain ⟨load,last,hin,hoff,tr,halt,written,cells,hcard,cover⟩ :=
    exec (input x).spell (Schoolbook.raw (output x).spell) n _ _ run
  simp only [Schoolbook.raw_zero, Tree.spell_length, max_self] at *
  refine ⟨load,last,_,hin,hoff,tr,halt,written,?_,cells,hcard.trans ?_,cover⟩
  · have ht : (2*C+1)*(time x+1) ≤ D*(time x+1) :=
      Nat.mul_le_mul_right _ (le_max_left ..)
    rw [Nat.add_mul, Nat.mul_assoc, Nat.one_mul] at ht
    omega
  · have hc : 4*(C*(space x+1))+5 ≤ (4*C+5)*(space x+1) := by
      rw [Nat.add_mul, Nat.mul_assoc]; omega
    exact (Nat.mul_le_mul_left K hc).trans <| by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (le_max_right ..)

end Space.BoundedTask

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionDiagonal
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Euclidean error in a streamed phase diagonal

The input is the represented vector at the beginning of the layer. Coefficient
errors scale with its Euclidean norm, whereas scalar rounding errors accrue in
quadrature over the array.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

variable {ι : Type*} [Fintype ι]

/-- Uniform per-record errors in a complex array accumulate in quadrature. -/
theorem euclidean_norm_le_of_coordinates (z : EuclideanSpace ℂ ι) {u : ℝ}
    (hu : 0 ≤ u) (h : ∀ i, ‖z i‖ ≤ u) :
    ‖z‖ ≤ Real.sqrt (Fintype.card ι) * u := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (by positivity)]
  calc
    ∑ i, ‖z i‖ ^ 2 ≤ ∑ _i : ι, u ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) _
    _ = _ := by simp

/-- Coordinatewise relative errors carry no dimension-dependent factor in ℓ². -/
theorem euclidean_norm_le_mul_of_coordinates (z x : EuclideanSpace ℂ ι) {u : ℝ}
    (hu : 0 ≤ u) (h : ∀ i, ‖z i‖ ≤ u * ‖x i‖) :
    ‖z‖ ≤ u * ‖x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (h i) 2

/-- Apply a diagonal to represented inputs, including a uniform absolute error
in its streamed coefficients and a uniform rounding error on every output. -/
theorem phaseLayer_error_le (c c' : ι → ℂ) (x y : EuclideanSpace ℂ ι)
    {u M : ℝ} (hu : 0 ≤ u) (hx : ‖x‖ ≤ M)
    (hc : ∀ i, ‖c' i - c i‖ ≤ u) (hy : ∀ i, ‖y i - c' i * x i‖ ≤ u) :
    ‖y - WithLp.toLp 2 (fun i => c i * x i)‖ ≤
      u * (M + Real.sqrt (Fintype.card ι)) := by
  let ideal : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun i => c i * x i)
  let approx : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun i => c' i * x i)
  have hround : ‖y - approx‖ ≤ Real.sqrt (Fintype.card ι) * u :=
    euclidean_norm_le_of_coordinates _ hu hy
  have hcoef : ‖approx - ideal‖ ≤ u * ‖x‖ := by
    apply euclidean_norm_le_mul_of_coordinates _ _ hu
    intro i
    change ‖c' i * x i - c i * x i‖ ≤ u * ‖x i‖
    rw [← sub_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (hc i) (norm_nonneg _)
  calc
    ‖y - ideal‖ ≤ ‖y - approx‖ + ‖approx - ideal‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ Real.sqrt (Fintype.card ι) * u + u * M :=
      add_le_add hround (hcoef.trans (mul_le_mul_of_nonneg_left hx hu))
    _ = _ := by ring

/-- The working precision of the multiplication algorithm meets the local
layer allowance on the whole padded array. -/
theorem phaseLayer_dyadic_error_le {k : ℕ} (hk : 1 ≤ k)
    (hcard : Fintype.card ι = 2 ^ k) (c c' : ι → ℂ) (x y : EuclideanSpace ℂ ι)
    (hx : ‖x‖ ≤ (2 : ℝ) ^ (13*k))
    (hc : ∀ i, ‖c' i - c i‖ ≤ ((2 : ℝ) ^ (70*k))⁻¹)
    (hy : ∀ i, ‖y i - c' i * x i‖ ≤ ((2 : ℝ) ^ (70*k))⁻¹) :
    ‖y - WithLp.toLp 2 (fun i => c i * x i)‖ ≤ ((2 : ℝ) ^ (50*k))⁻¹ := by
  apply (phaseLayer_error_le c c' x y (by positivity) hx hc hy).trans
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat, inv_mul_le_iff₀ (by positivity)]
  have hs : Real.sqrt ((2 : ℝ)^k) ≤ (2 : ℝ)^(13*k) :=
    (Real.sqrt_le_self_iff.mpr (.inr (one_le_pow₀ (by norm_num)))).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  calc
    (2 : ℝ)^(13*k) + Real.sqrt (2^k) ≤ 2^(13*k) + 2^(13*k) := by gcongr
    _ = 2^(13*k+1) := by rw [pow_succ]; ring
    _ ≤ 2^(20*k) := pow_le_pow_right₀ (by norm_num) (by omega)
    _ = 2^(70*k) * ((2 : ℝ)^(50*k))⁻¹ := by
      rw [show 70*k = 20*k + 50*k by omega, pow_add]
      field_simp

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionBlockPhaseRank
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Padded phase table addresses in synchronized block order

Grouping consecutive tape fields leaves the rank of a record unchanged. The
low-numbered blocks occupy the least significant positions, and the fields
inside each block have the same order as the corresponding original axes.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BoxFin
open Finset SynchronizedBlocks

variable (box : List (ℕ × ℕ))

variable {box} {k l : ℕ} (hb : BoxShape.Valid k l box)

include hb in
theorem prod_blockRadix (hd : 4 ≤ box.length) : ∏ j, blockRadix box j = 2^k := by
  let r (i : Fin box.length) := 2^(box.get i).1
  change (∏ j, ∏ i, r (axis j i)) = _
  rw [← Fintype.prod_sigma (fun s : Σ j : Fin (box.length/4), Fin (count j) => r (axis s.1 s.2))]
  change (∏ s, r (coordinates hd s)) = _
  rw [(coordinates hd).prod_comp r]
  dsimp [r]
  rw [prod_pow_eq_pow_sum]
  exact congrArg (fun n => 2^n) ((Fin.sum_univ_fun_getElem box Prod.fst).trans hb.widthSum)

include hb in
theorem blockRadix_bounds (j : Fin (box.length/4)) :
    2 ≤ blockRadix box j ∧ blockRadix box j ≤ 2^(7*l) := by
  rw [blockRadix, prod_pow_eq_pow_sum]
  have bounds (i : Fin box.length) := hb.axisBounds _ (List.get_mem box i)
  have hu := bitWidth_le (fun i : Fin box.length => (box.get i).1) (fun i => (bounds i).2.1) j
  constructor
  · have hp := (bounds (axis j (firstAxis j))).1
    have h := single_le_sum (f := fun i : Fin (count j) => (box.get (axis j i)).1)
      (fun _ _ => Nat.zero_le _) (mem_univ (firstAxis j))
    exact (Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ _ by omega))
  · exact Nat.pow_le_pow_right (by decide) hu

end BoxFin

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionCartesian
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Adic.shoots_length _root_.OAI.Computability.IntegerMultiplication.Bits.shift_value _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Spindle.plus_acres _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_cons _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_nil _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Cartesian products of encoded streams

To build a row, replicate the prefix record using a unary ruler read from the
local table, then zip it with the table. To build the entire stream, use the
same procedure to attach a private copy of the table to every prefix. All
replications, zips and list traversals use the P192 stack commands.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Cartesian

open IntegerMultiplication.Code

variable {X Y : Type*} [Codec X] [Codec Y]

omit [Codec X] [Codec Y] in
private theorem zipConstantLeft (x : X) (l : List Y) :
    (List.replicate l.length x).zip l = l.map fun y => (x,y) := by
  induction l with
  | nil => rfl
  | cons y l ih => simp [List.replicate_succ, ih]

/-- Form one row of pairs with a common left-hand record. -/
theorem broadcastLeft :
    Computes (fun s : X × List Y => (s.2.length + 1) * size s.1 + size s.2)
      (fun s => s.2.map fun y => (s.1,y)) := by
  let copies (s : X × List Y) := List.replicate s.2.length s.1
  have prep : Easy (fun s : X × List Y => ((ruler s.2,s.1),s.2)) := by fun_prop
  have dup := (generate.on (fun s : X × List Y => (ruler s.2,s.1))).left
    (fun s => send s.2)
  simp only [ruler_length] at dup
  have alg := (Task.compose prep dup).compose <| zip_spec.on
    (fun s : X × List Y => ⟨(copies s,s.2), by simp [copies]⟩)
  simpa only [copies, zipConstantLeft] using (alg.bound 6 (b' := fun s =>
    (s.2.length + 1) * size s.1 + size s.2) (fun s => by
      change size s + (s.2.length+1)*size s.1 + size (copies s,s.2) + 1 ≤ _
      simp only [copies, size_prod, sizeReplicate, Nat.add_mul, Nat.mul_add,
        Nat.mul_one, Nat.one_mul]
      have hlen := Nat.le_mul_of_pos_right s.2.length (size_pos s.1)
      omega))

/-- The command also accepts empty streams and charges their initial scan. -/
theorem cartesianAll :
    Computes (fun s : List X × List Y =>
      size s.1 * (s.2.length+1) + size s.2 * (s.1.length+1))
      (fun s => s.1.flatMap fun x => s.2.map fun y => (x,y)) := by
  let rows (s : List X × List Y) := s.1.map fun x => (x,s.2)
  let outputs (s : List X × List Y) := s.1.map fun x => s.2.map fun y => (x,y)
  have run := broadcastRight.compose ((broadcastLeft (X := X) (Y := Y)).mapping.on rows)
  have flat := (Easy.flatten (X := X × Y)).on outputs
  simp only [rows, List.map_map, Function.comp_def] at run
  apply (run.compose flat).bound 5
  intro s
  have h := cartesian_row_budget s.1 s.2
  change size s.1 + (s.1.length + 1) * size s.2 +
    (size (rows s) + costSum _ (rows s)) + size (outputs s) + 1 ≤ _
  have hinput : size s.1 ≤ size s.1 * (s.2.length+1) := Nat.le_mul_of_pos_right _ (by omega)
  change size (rows s) + costSum _ (rows s) + size (outputs s) ≤ _ at h
  rw [Nat.mul_comm (s.1.length+1) (size s.2)]
  omega

/-- Lexicographic Cartesian product, charging each input symbol once per
record on the opposite side. -/
theorem cartesian {I : Type*} (l : I → List X) (r : I → List Y)
    (hl : ∀ i, l i ≠ []) (hr : ∀ i, r i ≠ []) :
    Task (fun i => size (l i) * (r i).length + size (r i) * (l i).length)
      (fun i => send (l i,r i))
      (fun i => send ((l i).flatMap fun x => (r i).map fun y => (x,y))) := by
  apply (cartesianAll.on (fun i => (l i,r i))).bound 2
  intro i
  have hl' := List.length_pos_iff.mpr (hl i)
  have hr' := List.length_pos_iff.mpr (hr i)
  have := Nat.le_mul_of_pos_right (size (l i)) hr'
  have := Nat.le_mul_of_pos_right (size (r i)) hl'
  simp only [Nat.mul_add, Nat.mul_one]
  omega

end Cartesian

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionGrid
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.FixedPoint.coefficientWords_length _root_.OAI.Computability.NearSquareRoot.FixedPoint.extendTable_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherProgram.lift_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Width and accuracy of complex record multiplication

A complex record uses P192's signed pair of fixed-width words. Its multiplication
forms four full signed integer products, adds and subtracts them in pairs,
shifts both components towards zero, and re-encodes at the original width.
The integer headroom below covers products of two represented operands of norm
up to `2^(13k)`, including before the fractional bits are discarded.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedPoint

open IntegerMultiplication

private theorem product_norm_le {x y : ℂ} {k : ℕ}
    (hx : ‖x‖ ≤ (2 : ℝ) ^ (13 * k)) (hy : ‖y‖ ≤ (2 : ℝ) ^ (13 * k)) :
    ‖x * y‖ ≤ (2 : ℝ) ^ (26 * k) := by
  rw [norm_mul, show 26 * k = 13 * k + 13 * k by omega, pow_add]
  exact mul_le_mul hx hy (norm_nonneg _) (by positivity)

/-- Linear width suffices before returning the product to the stored grid. -/
theorem product_fits {x y : ℂ} {k : ℕ}
    (hx : ‖x‖ ≤ (2 : ℝ) ^ (13 * k)) (hy : ‖y‖ ≤ (2 : ℝ) ^ (13 * k)) :
    ‖x * y‖ * (2 : ℝ) ^ fractionBits k + 2 < (2 : ℝ) ^ componentBits k := by
  calc
    _ ≤ (2 : ℝ) ^ (26 * k) * 2 ^ fractionBits k + 2 := by
      gcongr; exact product_norm_le hx hy
    _ = (2 : ℝ) ^ (96 * k) * 2 + 2 := by
      rw [← pow_add, show 26 * k + fractionBits k = 96 * k + 1 by
        unfold fractionBits; omega, pow_succ]
    _ < (2 : ℝ) ^ componentBits k := by
      rw [componentBits, pow_add]
      norm_num
      linarith [show 1 ≤ (2 : ℝ) ^ (96 * k) from one_le_pow₀ (by norm_num)]

/-- Includes truncation of both signed components. -/
theorem multiply_error {k : ℕ} (x y : Record k)
    (hx : ‖value k x‖ ≤ (2 : ℝ) ^ (13 * k))
    (hy : ‖value k y‖ ≤ (2 : ℝ) ^ (13 * k)) :
    ‖value k (multiply k x y) - value k x * value k y‖ ≤ 1 / (2 : ℝ) ^ (70 * k) := by
  refine (Grid.confident (fractionBits k) x y (product_fits hx hy)).trans ?_
  rw [fractionBits, pow_succ]
  exact le_of_eq (by field_simp)

end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionPhaseStream
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.PhaseStream.length_addresses
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Prefix streams for tensor-product phase tables

At each pass the outer loop reads prefixes and the inner loop scans a local
coefficient table. These definitions keep the emitted records in tape order.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhaseStream

variable {α β : Type*}

/-- Address membership is the independent choice of one entry from each block. -/
theorem mem_addresses {tables : List (List α)} {xs : List α} :
    xs ∈ addresses tables ↔ List.Forall₂ (· ∈ ·) xs tables := by
  induction tables generalizing xs with
  | nil => cases xs <;> simp [addresses]
  | cons tab rest ih =>
    simp only [addresses, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨x, hx, ys, hys, rfl⟩
      exact .cons hx (ih.mp hys)
    · intro h
      cases h with
      | cons hx hxs => exact ⟨_, hx, _, ih.mpr hxs, rfl⟩

theorem length_of_mem_addresses {tables : List (List α)} {xs : List α}
    (h : xs ∈ addresses tables) : xs.length = tables.length :=
  (mem_addresses.mp h).length_eq

theorem forall_of_mem_addresses {tables : List (List α)} {xs : List α} {P : α → Prop}
    (h : xs ∈ addresses tables) (hP : ∀ tab ∈ tables, ∀ x ∈ tab, P x) : ∀ x ∈ xs, P x := by
  have hs := mem_addresses.mp h
  clear h
  induction hs with
  | nil => simp
  | @cons x tab xs tabs hmem _ ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hP tab (by simp) _ hmem
    · exact ih (fun t ht => hP t (by simp [ht])) y hy

/-- Folding the prefix-expansion passes gives one left-associated product per
lexicographically enumerated address. The operation may include rounding. -/
theorem foldl_extend (step : β → α → β) (prefixes : List β) (tables : List (List α)) :
    tables.foldl (extend step) prefixes =
      prefixes.flatMap fun p => (addresses tables).map (fun xs => xs.foldl step p) := by
  induction tables generalizing prefixes with
  | nil => simp [addresses]
  | cons tab rest ih =>
    simp only [List.foldl_cons, ih, extend, addresses, List.flatMap_assoc,
      List.flatMap_map, List.map_flatMap, List.map_map, Function.comp_def, List.foldl_cons]

theorem final_length (step : β → α → β) (prefixes : List β) (tables : List (List α)) :
    (tables.foldl (extend step) prefixes).length = prefixes.length * (tables.map List.length).prod := by
  induction tables generalizing prefixes with
  | nil => simp
  | cons tab tables ih => simp [ih, Nat.mul_assoc]

end PhaseStream

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionPhaseAddress
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.PhaseStream.length_addresses
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Addressing the coefficient records of a tensor phase
The list traversed by the physical prefix generator is put in the same
finite-index order used by the Euclidean-space diagonal action. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhaseStream

/-- A pointwise list invariant supplied by a tape-producing pass remains
valid when the same bytes are read as a fixed-width array. -/
theorem indexed_rel {α β : Type*} {n : ℕ} {xs : List α} {ys : List β}
    {R : α → β → Prop} (h : List.Forall₂ R xs ys) (hx : xs.length = n)
    (i : Fin n) : R (indexed xs hx i) (indexed ys (h.length_eq.symm.trans hx) i) :=
  h.get _ _

theorem norm_tensor_entry {α : Type*} (tables : List (List α)) (ideal : α → ℂ)
    (hunit : ∀ t ∈ tables, ∀ a ∈ t, ‖ideal a‖ = 1) {digits : List α}
    (h : digits ∈ addresses tables) : ‖(digits.map ideal).prod‖ = 1 := by
  rw [List.norm_prod, List.map_map]
  have hmap : digits.map ((fun z : ℂ => ‖z‖) ∘ ideal) = digits.map (fun _ => (1 : ℝ)) := by
    apply List.map_congr_left
    exact forall_of_mem_addresses h hunit
  rw [hmap]
  simp

end PhaseStream

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionGridAddressLookup
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Address order of the generated phase table

The first supplied local table is the most significant (outermost) coordinate
of the generated coefficient stream. Reversing the natural list of axis
tables puts the least significant axis first in the physical address.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhaseStream
variable {α : Type*}

private theorem getElem?_flatMap_row {β : Type*} (row : List α) (f : α → List β)
    (w : ℕ) (hw : ∀ a ∈ row, (f a).length = w) (j t : ℕ) (a : α)
    (hj : row[j]? = some a) (ht : t < w) :
    (row.flatMap f)[j*w+t]? = (f a)[t]? := by
  induction row generalizing j with
  | nil => simp at hj
  | cons b row ih =>
    have hb := hw b (by simp)
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
      subst a
      simp only [Nat.zero_mul, Nat.zero_add, List.flatMap_cons]
      exact List.getElem?_append_left (hb ▸ ht)
    | succ j =>
      simp only [List.getElem?_cons_succ] at hj
      rw [Nat.succ_mul, List.flatMap_cons, List.getElem?_append_right (by omega)]
      rw [hb, show j*w+w+t-w = j*w+t by omega]
      exact ih (fun a ha => hw a (by simp [ha])) j hj

/-- Looking up one tuple in the generated stream needs its mixed-radix rank
in row order. The row data need no distinctness or decidable equality. -/
theorem addresses_lookup (xs : List (List α × ℕ × α))
    (h : ∀ x ∈ xs, x.1[x.2.1]? = some x.2.2) :
    (addresses (xs.map Prod.fst))[BoxRank.position (xs.map fun x => x.1.length)
      (xs.map fun x => x.2.1)]? = some (xs.map fun x => x.2.2) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have tail := ih (fun y hy => h y (by simp [hy]))
    let rr := xs.map Prod.fst
    let j := BoxRank.position (xs.map fun y => y.1.length) (xs.map fun y => y.2.1)
    have hj : j < (addresses rr).length := by
      by_contra! hn
      have z := List.getElem?_eq_none (l := addresses rr) (i := j) hn
      rw [show (addresses rr)[j]? = some (xs.map fun y => y.2.2) from tail] at z
      contradiction
    simp only [List.map_cons, addresses, BoxRank.position]
    have size_rows : (xs.map fun y => y.1.length).prod = (addresses rr).length := by
      simp [rr, List.map_map, Function.comp_def]
    rw [size_rows, getElem?_flatMap_row _ _ _ (fun a _ => List.length_map ..) _ _ x.2.2
      (h x (by simp)) hj]
    simp only [List.getElem?_map]
    rw [tail]
    rfl

/-- The `CRT.rank` of independent local indices retrieves the tuple formed
from all of their local entries. The rows and output tuple are both supplied
slowest coordinate first. -/
theorem addresses_ofFn_rev {d : ℕ} (r : Fin d → ℕ) (v : ∀ i, Fin (r i) → α)
    (x : ∀ i, Fin (r i)) :
    (addresses ((List.ofFn fun i => List.ofFn (v i)).reverse))[CRT.rank r (fun i => (x i).val)]? =
        some ((List.ofFn (fun i => v i (x i))).reverse) := by
  let row (i : Fin d) : List α × ℕ × α := ⟨List.ofFn (v i), (x i).val, v i (x i)⟩
  have H := addresses_lookup ((List.ofFn row).reverse) (fun y hy => by
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp (List.mem_reverse.mp hy)
    subst y
    simp [row, (x i).isLt])
  simpa [row, List.map_reverse, List.map_ofFn, Function.comp_def, BoxRank.position_ofFn_rev] using H

theorem radixTable_range {d : ℕ} {r : Fin d → ℕ} (v : ∀ j, Fin (r j) → α) :
    (List.range d).map (radixTable v) = radixRows v := by
  apply List.ext_getElem <;> simp [radixTable,radixRows]
  intro i hi
  have hlen : i < ((List.ofFn fun a => List.ofFn (v a)).reverse).length := by simpa using hi
  rw [List.getElem?_eq_getElem hlen]
  simp

theorem radixTable_row {d : ℕ} {r : Fin d → ℕ} (v : ∀ j, Fin (r j) → α) {t : ℕ}
    (ht : t < d) : ∃ j, radixTable v t = List.ofFn (v j) := by
  have h : radixTable v t ∈ (List.range d).map (radixTable v) := List.mem_map_of_mem (List.mem_range.mpr ht)
  rw [radixTable_range] at h
  obtain ⟨j,hj⟩ := List.mem_ofFn.mp (List.mem_reverse.mp h)
  exact ⟨j,hj.symm⟩

theorem radixTable_count {d : ℕ} {r : Fin d → ℕ} (v : ∀ j, Fin (r j) → α) :
    ((List.range d).map (fun t => (radixTable v t).length)).prod = ∏ i, r i := by
  rw [show (fun t => (radixTable v t).length) = List.length ∘ radixTable v from rfl,
    ← List.map_map, radixTable_range]
  simp [radixRows, List.map_reverse, List.map_ofFn, Fin.prod_ofFn, Function.comp_def]

/-- The product of the local phase-table entries at the mixed-radix address
equals the single diagonal coefficient at the corresponding physical index. -/
theorem radixTable_coefficient {β : Type*} [CommMonoid β] {d : ℕ} {r : Fin d → ℕ}
    (v : ∀ j, Fin (r j) → α) (ideal : α → β) (x : ∀ j, Fin (r j)) :
    (((addresses ((List.range d).map (radixTable v))).map (fun xs => (xs.map ideal).prod))[CRT.rank r (fun i => (x i).val)]?) = some (∏ i, ideal (v i (x i))) := by
  rw [radixTable_range, radixRows, List.getElem?_map, addresses_ofFn_rev r v x]
  simp [List.map_reverse, List.map_ofFn, Function.comp_def, Fin.prod_ofFn]

end PhaseStream

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionGridDigits
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.born0 _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Cone.lookingZero _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.FixedPoint.coefficientWords_length _root_.OAI.Computability.NearSquareRoot.FixedPoint.extendTable_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherProgram.lift_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.binary_value _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exact digit records and the phase-stream seed -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedPoint

open IntegerMultiplication

private theorem scaled_digit_lt {k n : ℕ} (h : n ≤ 2 ^ (13 * k)) :
    n * 2 ^ fractionBits k < 2 ^ componentBits k := by
  calc
    _ ≤ 2 ^ (13 * k) * 2 ^ fractionBits k := Nat.mul_le_mul_right _ h
    _ < _ := by
      rw [← pow_add]
      apply Nat.pow_lt_pow_right (by decide)
      unfold fractionBits componentBits
      omega

theorem value_digit {k n : ℕ} (h : n ≤ 2 ^ (13 * k)) :
    value k (digitRecord k n) = (n : ℂ) := by
  let a : Grid.Cell := ⟨(n * 2 ^ fractionBits k : ℕ), 0⟩
  have ha : Grid.focus (componentBits k) a := by
    change |((n * 2 ^ fractionBits k : ℕ) : ℤ)| < (2 : ℤ) ^ _ ∧ |(0 : ℤ)| < 2 ^ _
    rw [Int.abs_natCast, abs_zero]
    exact ⟨by exact_mod_cast scaled_digit_lt h, by positivity⟩
  change Grid.toC (Grid.aspect (Grid.wrapMap _ a)) / _ = _
  rw [Grid.recovers _ ha]
  simp [a, Grid.toC]

theorem encodeDigit_eq {k : ℕ} (xs : Bits.Word) (h : Bits.value xs ≤ 2 ^ (13 * k)) :
    encodeDigit (xs, Code.tally (fractionBits k), Code.tally (componentBits k + 1)) =
      Dusk.mark (digitRecord k (Bits.value xs)) := by
  let w := componentBits k
  let p := fractionBits k
  have hwidth : (2 : ℕ)^w ≤ Dusk.period w := by
    have e := Dusk.period_s w
    rw [pow_succ] at e
    have : 0 < (2 : ℕ)^w := by positivity
    omega
  have hmod : Bits.value xs * 2^p < Dusk.period w := (scaled_digit_lt h).trans_le hwidth
  have hd : ZMod.val (digitRecord k (Bits.value xs)).re = Bits.value xs * 2^p := by
    change ZMod.val ((↑((↑(Bits.value xs * 2^p : ℕ)) : ℤ)) : Dusk.day w) = _
    simp only [Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hmod]
  apply Prod.ext
  · change Bits.sized (w+1) (Code.fill false (Code.tally p) ++ xs) = Dusk.trip _
    apply Bits.word_inject
    · rw [Dusk.trip_length, Bits.sized_length]
    · rw [Bits.sized_low, Bits.value_append, Code.fill_eq, Code.tally_length,
        Bits.zeroes, List.length_replicate, zero_add, Dusk.trips, hd, mul_comm]
      exact Nat.mod_eq_of_lt <| (scaled_digit_lt h).trans_le
        (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  change Code.fill false (Code.tally (w+1)) = Dusk.trip _
  apply Bits.word_inject
  · simp [Code.fill_eq, w]
  · simp [Code.fill_eq, digitRecord, Grid.wrapMap]

@[simp]
theorem value_seed (k : ℕ) : value k (digitRecord k 1) = 1 := by
  simpa using value_digit (k := k) (n := 1) (Nat.one_le_pow _ _ (by decide))

end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionGridStream
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.FixedPoint.value_seed _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherProgram.lift_fin
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Phase-table prefix multiplication on bounded records

The coefficient streams and operands can all use the grid for `2k+1`.
This leaves enough guard bits for the crude exponential error bound
`4^j` after at most `k` prefix multiplications. In particular neither
a stored prefix nor a local table entry can overflow the record.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedPoint

open IntegerMultiplication

private theorem tolerance_le_one (k : ℕ) : tolerance k ≤ 1 :=
  (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))

private theorem guard_absorbs {k j : ℕ} (hj : j ≤ k) :
    (4 : ℝ) ^ j * tolerance (guardedK k) ≤ tolerance k := by
  change (4 : ℝ) ^ j * (1 / _) ≤ 1 / _
  rw [← div_eq_mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
    show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  unfold guardedK
  omega

private theorem phase_limit (k : ℕ) : 2 ≤ (2 : ℝ) ^ (13 * guardedK k) := by
  calc
    2 = (2 : ℝ) ^ (1 : ℕ) := by simp
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by unfold guardedK; omega)

private theorem norm_of_approx {r a : ℂ} (ha : ‖a‖ = 1)
    (hr : ‖r - a‖ ≤ 1) : ‖r‖ ≤ 2 := by
  have h := norm_add_le (r - a) a
  rw [sub_add_cancel, ha] at h
  linarith

/-- The represented product along one address remains close to its tensor
coefficient, charging one signed rounded multiplication at each block. -/
theorem multiply_prefix {α : Type*} (k : ℕ) (ideal : α → ℂ)
    (stored : α → Record (guardedK k)) (seed : Record (guardedK k))
    (hseed : value _ seed = 1) (xs : List α) (hlen : xs.length ≤ k)
    (hunit : ∀ x ∈ xs, ‖ideal x‖ = 1)
    (htable : ∀ x ∈ xs, ‖value _ (stored x) - ideal x‖ ≤ tolerance (guardedK k)) :
    ‖value _ (xs.foldl (fun p a => multiply _ p (stored a)) seed) - (xs.map ideal).prod‖ ≤
      tolerance k := by
  suffices h : ‖value _ (xs.foldl (fun p a => multiply _ p (stored a)) seed) -
      (xs.map ideal).prod‖ ≤ (4 : ℝ) ^ xs.length * tolerance (guardedK k) from
    h.trans (guard_absorbs hlen)
  induction xs using List.reverseRecOn with
  | nil => simp [hseed, tolerance]
  | append_singleton xs x ih =>
    have hlt : xs.length + 1 ≤ k := by simpa using hlen
    have hlen' : xs.length ≤ k := by omega
    have hacc := ih hlen' (fun t h => hunit t (by simp [h])) (fun t h => htable t (by simp [h]))
    have hx := hunit x (by simp)
    have hs := htable x (by simp)
    let a := (xs.map ideal).prod
    let p := xs.foldl (fun p t => multiply _ p (stored t)) seed
    change ‖value _ p - a‖ ≤ _ at hacc
    have ha : ‖a‖ = 1 := by
      unfold a
      rw [List.norm_prod]
      have hmap : (xs.map ideal).map (fun z => ‖z‖) = xs.map (fun _ => (1 : ℝ)) := by
        rw [List.map_map]
        apply List.map_congr_left
        exact fun t ht => hunit t (by simp [ht])
      rw [hmap]
      simp
    have hp : ‖value _ p‖ ≤ 2 := norm_of_approx ha
      (hacc.trans ((guard_absorbs hlen').trans (tolerance_le_one k)))
    have hb : ‖value _ (stored x)‖ ≤ 2 := norm_of_approx hx (hs.trans (tolerance_le_one _))
    have hm := multiply_error p (stored x) (hp.trans (phase_limit k)) (hb.trans (phase_limit k))
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.map_append,
      List.map_singleton, List.prod_append, List.prod_singleton, List.length_append,
      List.length_singleton]
    change ‖value _ (multiply _ p (stored x)) - a * ideal x‖ ≤ _
    have delta :
        value _ (multiply _ p (stored x)) - a * ideal x =
          (value _ (multiply _ p (stored x)) - value _ p * value _ (stored x)) +
          ((value _ p - a) * value _ (stored x) + a * (value _ (stored x) - ideal x)) := by ring
    rw [delta]
    calc
      _ ≤ ‖value _ (multiply _ p (stored x)) - value _ p * value _ (stored x)‖ +
          (‖(value _ p - a) * value _ (stored x)‖ +
           ‖a * (value _ (stored x) - ideal x)‖) :=
        (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
      _ ≤ tolerance (guardedK k) +
          ((4 : ℝ) ^ xs.length * tolerance (guardedK k) * 2 + tolerance (guardedK k)) := by
        rw [norm_mul, norm_mul, ha, one_mul]
        gcongr
      _ ≤ _ := by
        have hpw : 1 ≤ (4 : ℝ) ^ xs.length := one_le_pow₀ (by norm_num)
        have hd : 0 ≤ tolerance (guardedK k) := by unfold tolerance; positivity
        rw [pow_succ]
        nlinarith [mul_le_mul_of_nonneg_right hpw hd]

/-- Accuracy of every encoded coefficient produced by the table scans, in
the same order as the tensor addresses. -/
theorem phase_stream_error {α : Type*} (k : ℕ) (tables : List (List α))
    (ideal : α → ℂ) (stored : α → Record (guardedK k)) (seed : Record (guardedK k))
    (hseed : value _ seed = 1) (hlen : tables.length ≤ k)
    (hunit : ∀ tab ∈ tables, ∀ a ∈ tab, ‖ideal a‖ = 1)
    (htable : ∀ tab ∈ tables, ∀ a ∈ tab,
      ‖value _ (stored a) - ideal a‖ ≤ 1 / (2 : ℝ) ^ (70 * guardedK k)) :
    List.Forall₂ (fun r z => ‖value _ r - z‖ ≤ 1 / (2 : ℝ) ^ (70 * k))
      (tables.foldl (PhaseStream.extend (fun p a => multiply _ p (stored a))) [seed])
      ((PhaseStream.addresses tables).map (fun xs => (xs.map ideal).prod)) := by
  rw [PhaseStream.foldl_extend]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  intro xs hxs
  exact multiply_prefix k ideal stored seed hseed xs
    ((PhaseStream.length_of_mem_addresses hxs).le.trans hlen)
    (PhaseStream.forall_of_mem_addresses hxs hunit)
    (PhaseStream.forall_of_mem_addresses hxs htable)

end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionGridPass
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.FixedPoint.coefficientWords_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Framed execution of a prefix-table pass -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedPoint

open IntegerMultiplication Code

private theorem map_size_le {α β : Type*} [Codec β] (g : α → β) (s : List α) (b : ℕ)
    (hg : ∀ x ∈ s, size (g x) + 1 ≤ b) : size (s.map g) ≤ s.length * b + 1 := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, size_cons, List.length_cons, Nat.succ_mul]
    have h₁ := hg x (by simp)
    have h₂ := ih (fun q hq => hg q (by simp [hq]))
    omega

theorem tableWords_size {w f : ℕ} (t : List (Dusk.Grain w)) (hf : f ≤ w+1) :
    size (tableWords f t) ≤ t.length * (12*(w+1))+1 := by
  apply map_size_le
  intro x _
  rw [size_prod, size_tally, tally_length, Dusk.volume]
  omega

theorem prefixWords_size {w : ℕ} (s : List (Dusk.Grain w)) :
    size (prefixWords s) ≤ s.length * (12*(w+1))+1 := by
  apply map_size_le
  intro x _
  rw [Dusk.volume]
  omega

private theorem pass_cost {a b sa sb w c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : w+1 ≤ c) (hsa : sa ≤ a*(12*(w+1))+1) (hsb : sb ≤ b*(12*(w+1))+1) :
    sb + sa + (sa*b+sb*a) + a*b*c + 1 ≤ 54*(a*b*c + 1) := by
  have bound (u s : ℕ) (hu : 0 < u) (hs : s ≤ u * (12*(w+1))+1) : s ≤ 13 * (u*c) := by
    have h₁ : u*(12*(w+1)) ≤ u*(12*c) := by gcongr
    have h₂ : 0 < u*c := Nat.mul_pos hu (by omega)
    nlinarith
  have h₁ : sa*b ≤ 13*(a*b*c) :=
    (Nat.mul_le_mul_right b (bound a sa ha hsa)).trans_eq (by ring)
  have h₂ : sb*a ≤ 13*(a*b*c) :=
    (Nat.mul_le_mul_right a (bound b sb hb hsb)).trans_eq (by ring)
  have h₃ := Nat.le_mul_of_pos_right sa hb
  have h₄ := Nat.le_mul_of_pos_right sb ha
  omega

/-- For every nonempty pair of a prefix stream and a local table, a single
fixed program builds their Cartesian product and applies the signed
fixed-point multiplier. The time includes exchanging the two source streams
and copying the table for every prefix. -/
theorem extendTable_bounded {I : Type} (w f : I → ℕ) (s t : (i : I) → List (Dusk.Grain (w i)))
    (hf : ∀ i, f i ≤ w i + 1) (hs : ∀ i, (s i) ≠ []) (ht : ∀ i, (t i) ≠ []) :
    Space.BoundedTask (fun i => (s i).length * (t i).length * GridTask.recordCost (w i))
      (fun i => (s i).length * (t i).length * (w i+1) + GridTask.recordCost (w i))
      (fun i => .fork (send (tableWords (f i) (t i))) (send (prefixWords (s i))))
      (fun i => send (prefixWords (extendTable (f i) (s i) (t i)))) := by
  let l i := prefixWords (s i)
  let r i := tableWords (f i) (t i)
  let xy i := (l i).flatMap fun x => (r i).map fun y => (x,y)
  have A := Task.exchange (fun i => send (r i)) (fun i => send (l i))
  have B := Cartesian.cartesian l r (fun i => by simpa [l, prefixWords] using hs i)
    (fun i => by simpa [r, tableWords] using ht i)
  have hlen : ∀ i, (xy i).length = (s i).length * (t i).length := by
    intro i
    simp [xy, List.length_flatMap, List.map_map, Function.comp_def, l, r, prefixWords, tableWords]
  have widths (i : I) (z) (hz : z ∈ xy i) : size z ≤ 20*(w i+1) := by
      rcases List.mem_flatMap.mp hz with ⟨x,hx,hrow⟩
      obtain ⟨y,hyi,rfl⟩ := List.mem_map.mp hrow
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨v,_,hv⟩ := List.mem_map.mp hyi
      subst y
      change size (Dusk.mark u) + (size (tally (f i)) + size (Dusk.mark v) + 1) + 1 ≤ _
      rw [Dusk.volume, Dusk.volume, size_tally, tally_length]
      have h := hf i
      omega
  have out (i : I) : (xy i).map Grid.adjust = prefixWords (extendTable (f i) (s i) (t i)) := by
    simp [xy,l,r,prefixWords,tableWords,extendTable,PhaseStream.extend,List.map_flatMap,
      List.flatMap_map, List.map_map,Function.comp_def,Grid.inject]
  let N i := (s i).length * (t i).length
  let volume i := N i * (w i+1)
  let c i := GridTask.recordCost (w i)
  have prep := Space.BoundedTask.of_time (A.compose B)
  have pcost (i : I) :
      size (r i) + size (l i) + (size (l i)*(r i).length + size (r i)*(l i).length) +
        1 ≤ 54 * (volume i + 1) := by
    have h := pass_cost (List.length_pos_iff.mpr (hs i)) (List.length_pos_iff.mpr (ht i))
      (le_rfl (a := w i+1)) (prefixWords_size _) (tableWords_size _ (hf i))
    simp only [r,l,prefixWords,tableWords,List.length_map]
    exact (by dsimp only [volume,N]; dsimp only [prefixWords,tableWords] at h; omega)
  have P := prep.bound (time' := volume) (space' := volume) 54 108
    pcost (fun i => by
      have h := pcost i
      change (size (r i) + size (l i) + 1) +
        (size (r i) + size (l i) + (size (l i) * (r i).length + size (r i) * (l i).length)) + 1 ≤ _
      omega)
  let V i : ℕ := N i * (21 * (w i+1)) + 1
  have wc (i : I) : w i+1 ≤ c i := GridTask.width_le_recordCost _
  have leR (i : I) (z) (hz : z ∈ xy i) : size z ≤ 20*c i :=
    (widths i z hz).trans (Nat.mul_le_mul_left 20 (wc i))
  obtain ⟨D,hD⟩ := GridTask.recordCost_scale 20
  have call : Task (fun v : (i : I) × Fin (xy i).length => 20*c v.1)
      (fun v => send ((xy v.1)[v.2.val])) (fun v => send (Grid.adjust ((xy v.1)[v.2.val]))) := by
    apply (GridTask.adjustTask.on (fun v : (i : I) × Fin (xy i).length => (xy v.1)[v.2.val])).bound (D+1)
    intro v
    have h := hD (w v.1) _ (widths v.1 _ (List.getElem_mem v.2.isLt))
    change GridTask.recordCost _ ≤ D * c v.1 at h
    change GridTask.recordCost _ + 1 ≤ (D+1) * (20*c v.1 + 1)
    nlinarith only [h, Nat.zero_le (D*c v.1), Nat.zero_le (c v.1), Nat.zero_le D]
  have batch := Space.BoundedTask.mapping xy Grid.adjust V (fun i => 20*c i) call
    (fun i => by
      have h := map_size_le id (xy i) (21*(w i+1)) (fun z hz => by have := widths i z hz; change size z + 1 ≤ 21 * (w i + 1); omega)
      simpa [V,N,hlen] using h)
    (fun i => by
      rw [out]
      have h := prefixWords_size (extendTable (f i) (s i) (t i))
      rw [extendTable_length] at h
      exact h.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 1))
    leR
  have run := (P.compose batch).conform (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun i => congrArg send (out i))
  apply run.bound 46 24
  · intro i
    change volume i + (V i + (xy i).length * (20*c i+1)) + 1 ≤ 46*(N i*c i+1)
    have h₁ : volume i ≤ N i*c i := Nat.mul_le_mul_left _ (wc i)
    have h₂ : N i ≤ N i*c i := Nat.le_mul_of_pos_right _ (by have := wc i; omega)
    have h₃ : (xy i).length = N i := hlen i
    rw [h₃]
    dsimp only [V,volume] at *
    nlinarith only [h₁,h₂,Nat.zero_le (N i*c i)]
  · intro i
    change max (volume i) (V i + 20*c i) + 1 ≤ 24*(volume i + c i + 1)
    have hv : V i = 21*volume i+1 := by dsimp only [V,volume] <;> ring
    rw [hv]
    omega

end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionGridStreamTask
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.FixedPoint.coefficientWords_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhaseStream.length_addresses _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherProgram.lift_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform taped construction of global phase coefficients -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedPoint

open IntegerMultiplication Code

private theorem prefixCount_growth {w : ℕ} (f : ℕ) (t : ℕ → List (Dusk.Grain w))
    (seed : Dusk.Grain w) (d : ℕ) (ht : ∀ j < d, 2 ≤ (t j).length) :
    ∀ j < d, 2 * (prefixAfter f t seed j).length ≤ (prefixAfter f t seed (j+1)).length := by
  intro j hj
  rw [prefixAfter, extendTable_length, Nat.mul_comm 2]
  exact Nat.mul_le_mul_left _ (ht j hj)

private theorem prefixCount_pos {w : ℕ} (f : ℕ) (t : ℕ → List (Dusk.Grain w))
    (seed : Dusk.Grain w) (d : ℕ) (ht : ∀ j < d, 2 ≤ (t j).length) :
    ∀ j ≤ d, 0 < (prefixAfter f t seed j).length := by
  intro j hj
  induction j with
  | zero => simp [prefixAfter]
  | succ j ih =>
    rw [prefixAfter, extendTable_length]
    exact Nat.mul_pos (ih (by omega)) ((by decide : 0 < 2).trans_le (ht j (by omega)))

private theorem prefixCount_total (R : ℕ → ℕ) (d : ℕ)
    (grow : ∀ j < d, 2 * R j ≤ R (j+1)) :
    ∑ j ∈ Finset.range d, R (j+1) ≤ 2 * R d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hs := ih (fun j hj => grow j (by omega))
    have ht := grow d (by omega)
    rw [Finset.sum_range_succ]
    omega

private theorem forest_index_count (g : ℕ → Tree) (d : ℕ) :
    (Task.forest g (List.range d)).count = (∑ j ∈ Finset.range d, ((g j).count + 1)) + 1 := by
  rw [Task.forest_count]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.range_succ, List.length_append, costSum_cat, Finset.sum_range_succ]
    simp only [List.length_singleton, costSum_cons, costSum_nil]
    omega

/-- The full sequence of table-extension passes uses one framed register
program. The bound is proportional to the final record count times the
per-record multiply clock, regardless of the varying number of tables.
The input forest includes every supplied local table and its precision rulers. -/
theorem prefixAfter_bounded {I : Type} (w f d : I → ℕ) (t : (i : I) → ℕ → List (Dusk.Grain (w i)))
    (seed : (i : I) → Dusk.Grain (w i)) (hf : ∀ i, f i ≤ w i+1)
    (ht : ∀ i j, j < d i → 2 ≤ (t i j).length) :
    Space.BoundedTask (fun i => (prefixAfter (f i) (t i) (seed i) (d i)).length * GridTask.recordCost (w i))
      (fun i => (prefixAfter (f i) (t i) (seed i) (d i)).length * (w i+1) + GridTask.recordCost (w i))
      (fun i => .fork
        (send ((List.range (d i)).map fun j => tableWords (f i) (t i j)))
        (send (prefixWords [seed i])))
      (fun i => send (prefixWords (prefixAfter (f i) (t i) (seed i) (d i)))) := by
  let s i j := prefixAfter (f i) (t i) (seed i) j
  let c i := GridTask.recordCost (w i)
  let a i j := (s i (j+1)).length * c i
  let X := (i : I) × Fin (d i)
  let x (v : X) := s v.1 v.2.val
  let y (v : X) := t v.1 v.2.val
  have hx (v : X) : x v ≠ [] := List.length_pos_iff.mp
    (prefixCount_pos _ _ _ _ (ht v.1) _ v.2.isLt.le)
  have hy (v : X) : y v ≠ [] := List.length_pos_iff.mp ((by decide : 0 < 2).trans_le
    (ht v.1 v.2.val v.2.isLt))
  have step := extendTable_bounded (fun v : X => w v.1) (fun v => f v.1) x y
    (fun v => hf v.1) hx hy
  let table i j := send (tableWords (f i) (t i j))
  let state i j := send (prefixWords (s i j))
  let unit i := w i + 1
  let scratch i j := (s i (j+1)).length * unit i + c i
  let volume i := 30 * ((s i (d i)).length * unit i + c i + 1)
  have hb {i : I} (j : ℕ) (hj : j < d i) :
      (table i j).count + 1 ≤ 14 * ((s i (j+1)).length * unit i) := by
    have H := tableWords_size (t i j) (hf i)
    have pre := prefixCount_pos (f i) (t i) (seed i) _ (ht i) j hj.le
    have out : (s i (j+1)).length = (s i j).length * (t i j).length := extendTable_length ..
    have hle : (t i j).length ≤ (s i (j+1)).length := by
      rw [out, Nat.mul_comm]
      exact Nat.le_mul_of_pos_right _ pre
    have m := Nat.mul_le_mul_right (12*(w i+1)) hle
    have hp := Nat.mul_pos (prefixCount_pos (f i) (t i) (seed i) _ (ht i) (j+1) (by omega))
      (Nat.succ_pos (w i))
    change size (tableWords (f i) (t i j)) + 1 ≤ 14 * ((s i (j+1)).length * (w i+1))
    change 0 < (s i (j+1)).length * (w i+1) at hp
    nlinarith only [H,m,hp]
  have old {i : I} (j : ℕ) (hj : j ≤ d i) : (s i j).length ≤ (s i (d i)).length := by
    have hg := prefixCount_growth (f i) (t i) (seed i) _ (ht i)
    have hmono (n : ℕ) (hn : n ≤ d i) (hjn : j ≤ n) : (s i j).length ≤ (s i n).length := by
      induction n with
      | zero => have : j = 0 := by omega
                simp [this]
      | succ n ih =>
        rcases eq_or_lt_of_le hjn with rfl | lt
        · rfl
        · have H := ih (by omega) (by omega)
          have tt := hg n (by omega)
          change 2*(s i n).length ≤ (s i (n+1)).length at tt
          omega
    exact hmono _ le_rfl hj
  have passes := Space.BoundedTask.indexedPasses d table state a scratch volume
    (step.conform (by intro v; simp [a,s,x,y,prefixAfter,c])
      (by intro v; simp [scratch,s,x,y,prefixAfter,c,unit]) (fun _ => rfl) (fun _ => rfl))
    (fun i => by
      have sumBound := Finset.sum_le_sum (s := Finset.range (d i))
        (fun j hj => hb (i := i) j (Finset.mem_range.mp hj))
      have grow := prefixCount_total (fun j => (s i j).length) (d i) (prefixCount_growth _ _ _ _ (ht i))
      rw [← Finset.mul_sum, ← Finset.sum_mul] at sumBound
      have hn := Nat.mul_le_mul_left 14 (Nat.mul_le_mul_right (unit i) grow)
      rw [Nat.mul_assoc] at hn
      rw [forest_index_count]
      dsimp only [volume]
      omega)
    (fun i j hj => by
      have h := prefixWords_size (s i j)
      have m := Nat.mul_le_mul_right (12*(w i+1)) (old j hj)
      change size (prefixWords (s i j)) ≤ _
      dsimp only [volume,unit]
      nlinarith only [h,m,Nat.zero_le (c i),Nat.zero_le ((s i (d i)).length * (w i+1))])
    (fun i j hj => by
      have m := Nat.mul_le_mul_right (unit i) (old (j+1) (by omega : j+1 ≤ d i))
      dsimp only [volume,scratch]
      omega)
  have eqin (i : I) :
      Task.forest (table i) (List.range (d i)) =
      send ((List.range (d i)).map fun j => tableWords (f i) (t i j)) := by
    rw [← Task.forest_send, Task.forest_map]
  have run := passes.conform (fun _ => rfl) (fun _ => rfl)
    (fun i => congrArg (fun z => Tree.fork z (state i 0)) (eqin i)) (fun _ => rfl)
  apply run.bound 32 32
  swap
  · intro i
    change volume i + 1 ≤ 32 * ((s i (d i)).length * unit i + c i + 1)
    dsimp only [volume]
    omega
  intro i
  have hw : w i+1 ≤ c i := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hc : 0 < c i := by omega
  have cost j (hj : j < d i) :
      a i j + (table i j).count + 1 ≤ 16 * ((s i (j+1)).length * c i) := by
    have h := hb (i := i) j hj
    have m := Nat.mul_le_mul_right (s i (j+1)).length hw
    rw [Nat.mul_comm, Nat.mul_comm (c i)] at m
    change (s i (j+1)).length * unit i ≤ (s i (j+1)).length * c i at m
    dsimp only [a]
    omega
  have Hsum := Finset.sum_le_sum (s := Finset.range (d i))
    (fun j hj => cost j (Finset.mem_range.mp hj))
  have Hgrowth := prefixCount_total (fun j => (s i j).length) (d i)
    (prefixCount_growth _ _ _ _ (ht i))
  rw [← Finset.mul_sum, ← Finset.sum_mul] at Hsum
  have hn := Nat.mul_le_mul_left 16 (Nat.mul_le_mul_right (c i) Hgrowth)
  change (∑ j ∈ Finset.range (d i), (a i j + (table i j).count + 1)) + 1 + 1 ≤
    32 * ((s i (d i)).length * c i + 1)
  rw [Nat.mul_assoc] at hn
  omega

private theorem phaseStreamRecords_foldl {α : Type*} (k : ℕ) (t : ℕ → List α)
    (store : α → Record (guardedK k)) (d : ℕ) :
    phaseStreamRecords k t store d = ((List.range d).map t).foldl
      (PhaseStream.extend (fun p x => multiply _ p (store x))) [digitRecord _ 1] := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change extendTable (w := componentBits (guardedK k)) _ (phaseStreamRecords k t store d) ((t d).map store) = _
    rw [ih,List.range_succ,List.map_append,List.foldl_append]
    simp [extendTable, PhaseStream.extend, multiply, List.map_map, Function.comp_def]

/-- The number of coefficients written equals the product of the local table
lengths, including a single coefficient when the descriptor has no tables. -/
theorem phaseStreamRecords_count {α : Type*} (k : ℕ) (t : ℕ → List α)
    (store : α → Record (guardedK k)) (d : ℕ) :
    (phaseStreamRecords k t store d).length =
      ((List.range d).map (fun j => (t j).length)).prod := by
  rw [phaseStreamRecords_foldl, PhaseStream.final_length]
  simp [List.map_map, Function.comp_def]

/-- The same phase coefficients meet the numerical error and resource bounds.
The framed program copies the supplied local tables. Its peak space includes
all resident records plus the workspace of one short multiplication. -/
theorem physicalPhaseStream {I α : Type} (k d : I → ℕ) (t : I → ℕ → List α)
    (store : (i : I) → α → Record (guardedK (k i))) (ideal : I → α → ℂ)
    (hd : ∀ i, d i ≤ k i) (ht : ∀ i j, j < d i → 2 ≤ (t i j).length)
    (hunit : ∀ i j, j < d i → ∀ a ∈ t i j, ‖ideal i a‖ = 1)
    (herr : ∀ i j, j < d i → ∀ a ∈ t i j,
      ‖value _ (store i a) - ideal i a‖ ≤ 1 / (2 : ℝ) ^ (70 * guardedK (k i))) :
    let r i := phaseStreamRecords (k i) (t i) (store i) (d i)
    let clock i := (r i).length * GridTask.recordCost (k i)
    let input i := Tree.fork
      (send ((List.range (d i)).map (fun j =>
        tableWords (fractionBits (guardedK (k i))) ((t i j).map (store i)))))
      (send (prefixWords [digitRecord (guardedK (k i)) 1]))
    let output i := send (prefixWords (r i))
    let peak i := (r i).length * (k i + 1) + GridTask.recordCost (k i)
    (Space.BoundedTask clock peak input output ∧ PhysicalWalsh.TapeTask clock peak input output) ∧
    ∀ i, List.Forall₂ (fun v z => ‖value _ v - z‖ ≤ 1 / (2 : ℝ) ^ (70 * k i)) (r i)
      ((PhaseStream.addresses ((List.range (d i)).map (t i))).map (fun xs => (xs.map (ideal i)).prod)) := by
  dsimp only
  constructor
  · have run := prefixAfter_bounded (fun i => componentBits (guardedK (k i)))
      (fun i => fractionBits (guardedK (k i))) d (fun i j => (t i j).map (store i))
      (fun i => digitRecord (guardedK (k i)) 1)
      (fun i => by unfold componentBits fractionBits; omega)
      (fun i j hj => by simpa using ht i j hj)
    obtain ⟨C,hC⟩ := GridTask.recordCost_scale 300
    refine (fun frame => ⟨frame, frame.release⟩) (run.bound (C+1) (C+301) ?_ ?_)
    · intro i
      have hbound : componentBits (guardedK (k i)) ≤ 300 * (k i + 1) := by
        unfold componentBits guardedK
        omega
      have hs := hC (k i) _ hbound
      let N := (phaseStreamRecords (k i) (t i) (store i) (d i)).length
      change N * GridTask.recordCost (componentBits (guardedK (k i))) + 1 ≤
        (C+1) * (N * GridTask.recordCost (k i) + 1)
      nlinarith only [Nat.mul_le_mul_left N hs, Nat.zero_le (N * GridTask.recordCost (k i)), Nat.zero_le C]
    · intro i
      let wi := componentBits (guardedK (k i))
      let N := (phaseStreamRecords (k i) (t i) (store i) (d i)).length
      have hw : wi+1 ≤ 300*(k i+1) := by dsimp [wi,componentBits,guardedK]; omega
      have hc := hC (k i) wi (le_trans (Nat.le_succ _) hw)
      change N*(wi+1) + GridTask.recordCost wi + 1 ≤
        (C+301) * (N*(k i+1) + GridTask.recordCost (k i) + 1)
      nlinarith only [hc, Nat.mul_le_mul_left N hw, Nat.zero_le C,
        Nat.zero_le (C*(N*(k i+1))), Nat.zero_le (GridTask.recordCost (k i)), Nat.zero_le (N*(k i+1))]
  · intro i
    rw [phaseStreamRecords_foldl]
    apply phase_stream_error _ _ _ _ _ (value_seed _)
    · simpa using hd i
    · intro tab htab a ha
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp htab
      exact hunit i j (List.mem_range.mp hj) a ha
    · intro tab htab a ha
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp htab
      exact herr i j (List.mem_range.mp hj) a ha

/-- On the full padded box the per-invocation scratch fits within a single
array. This gives an absolute linear-space bound for the entire prefix
construction from the bound expressed in `physicalPhaseStream`. -/
theorem phasePeak_on_box (k : ℕ) :
    2^k * (k+1) + GridTask.recordCost k ≤ 2 * (2^k * (k+1)) := by
  have hk : k+1 ≤ 2^k := Nat.lt_two_pow_self
  have hlog : Nat.clog 2 (k+1) ≤ k := (Nat.clog_le_iff_le_pow (by decide)).mpr hk
  have hc : Nat.clog 2 (k+1)+1 ≤ 2^k := by omega
  have h := Nat.mul_le_mul_right (k+1) hc
  dsimp [GridTask.recordCost]
  rw [Nat.mul_comm (Nat.clog 2 (k+1)+1)] at h
  omega

end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionMixed
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Cone.lookingZero _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.FixedPoint.coefficientWords_length _root_.OAI.Computability.NearSquareRoot.FixedPoint.extendTable_length _root_.OAI.Computability.NearSquareRoot.FixedPoint.value_seed _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherProgram.lift_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Multiplying a data record by a guarded phase coefficient

Input and coefficient may have different fractional precisions and signed
widths. The P192 command drops the coefficient's fractional bits after the
full signed product and writes the result at the original data width.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedPoint

open IntegerMultiplication

theorem multiplyCoefficient_encoding {wd wc : ℕ} (pc : ℕ) (x : Dusk.Grain wd) (c : Dusk.Grain wc) :
    Grid.adjust (Dusk.mark x, Code.tally pc, Dusk.mark c) =
      Dusk.mark (multiplyCoefficient pc x c) := Grid.inject ..

private theorem mixedContent {wd wc : ℕ} (pc : ℕ) (x : Dusk.Grain wd) (c : Dusk.Grain wc)
    (h : Grid.focus wd (Grid.divA pc (Grid.aspect x * Grid.aspect c))) :
    Grid.aspect (multiplyCoefficient pc x c) = Grid.divA pc (Grid.aspect x * Grid.aspect c) := by
  let row := Grid.rest (Code.tally pc, Grid.timesG (Grid.disp (Dusk.mark x), Grid.disp (Dusk.mark c)))
  have hr : Grid.content row = Grid.divA pc (Grid.aspect x * Grid.aspect c) := by
    dsimp only [row]
    rw [Grid.rest_r, Grid.key_M, Grid.pullG, Grid.pullG]
  have hr' : Grid.focus (wd+1) (Grid.content row) := by
    rw [hr, Grid.focus, Grid.tiny, pow_succ]
    have hn := pow_pos (by norm_num : (0:ℤ)<2) wd
    unfold Grid.focus Grid.tiny at h
    norm_num1 at *
    exact ⟨by omega, by omega⟩
  change Grid.aspect (Grid.wrapMap wd (Grid.content (Grid.fit (Code.tally (wd+1), row)))) = _
  rw [Grid.fit_small _ _ hr', hr, Grid.recovers _ h]

/-- The quantization error is determined by the output mesh alone. This also
covers a wider scalar obtained by a long prefix product of local phases. -/
theorem multiplyCoefficient_error {wd wc : ℕ} (pd pc : ℕ) (x : Dusk.Grain wd) (c : Dusk.Grain wc)
    (h : ‖Grid.meaning pd wd x * Grid.meaning pc wc c‖ * (2 : ℝ)^pd + 2 < 2^wd) :
    ‖Grid.meaning pd wd (multiplyCoefficient pc x c) - Grid.meaning pd wd x * Grid.meaning pc wc c‖ ≤
      2 / (2 : ℝ)^pd := by
  let a := Grid.aspect x * Grid.aspect c
  have he : Grid.toC a / (2 : ℂ)^pc / (2 : ℂ)^pd =
      Grid.meaning pd wd x * Grid.meaning pc wc c := by
    simp only [a, map_mul, Grid.meaning]
    field
  have emb := Grid.embedded pc a
  have hb : ‖Grid.toC (Grid.divA pc a)‖ ≤ ‖Grid.toC a / (2 : ℂ)^pc‖ + 2 := by
    have le := norm_le_norm_sub_add (Grid.toC (Grid.divA pc a)) (Grid.toC a / (2 : ℂ)^pc)
    linarith
  have hd : ‖Grid.toC a / (2 : ℂ)^pc‖ =
      ‖Grid.meaning pd wd x * Grid.meaning pc wc c‖ * 2^pd := by
    rw [← he, norm_div (Grid.toC a / (2 : ℂ)^pc), norm_pow, show ‖(2 : ℂ)‖ = (2:ℝ) by norm_num,
      div_mul_cancel₀ _ (by positivity)]
  rw [hd] at hb
  rw [Grid.meaning, mixedContent pc x c (Grid.short _ (Grid.into _) (hb.trans_lt h)), ← he,
    ← sub_div, norm_div, norm_pow, show ‖(2 : ℂ)‖ = (2:ℝ) by norm_num]
  exact div_le_div_of_nonneg_right emb (by positivity)

variable {ι : Type*} [Fintype ι]

/-- A full encoded phase pass with a separate coefficient width and shared
fractional descriptor. Only the final coefficient accuracy is assumed. -/
theorem applyPhase_error {k pc wc : ℕ} (hk : 1 ≤ k) (hcard : Fintype.card ι = 2^k)
    (x : ι → Record k) (c : ι → Dusk.Grain wc) (phase : ι → ℂ) (hu : ∀ j, ‖phase j‖ = 1)
    (hx : ‖recordArray x‖ ≤ (2 : ℝ)^(13*k))
    (hc : ∀ j, ‖Grid.meaning pc wc (c j) - phase j‖ ≤ 1 / (2 : ℝ)^(70*k)) :
    ‖recordArray (fun j => multiplyCoefficient pc (x j) (c j)) -
        phaseLayerIsometry phase hu (recordArray x)‖ ≤ 1 / (2 : ℝ)^(50*k) := by
  rw [one_div]
  apply phaseLayer_dyadic_error_le hk hcard phase (fun j => Grid.meaning pc wc (c j)) _ _ hx
    (by simpa only [one_div] using hc)
  intro j
  have hcn : ‖Grid.meaning pc wc (c j)‖ ≤ 2 := by
    have hh := norm_le_norm_sub_add (Grid.meaning pc wc (c j)) (phase j)
    rw [hu] at hh
    linarith [hc j, (div_le_one (by positivity : 0 < (2:ℝ)^(70*k))).mpr (one_le_pow₀ (by norm_num))]
  have hcn' : ‖Grid.meaning pc wc (c j)‖ ≤ (2 : ℝ)^(13*k) := by
    apply hcn.trans
    simpa only [pow_one] using (pow_le_pow_right₀ (a := (2 : ℝ)) (by norm_num)
      (show 1 ≤ 13*k by omega))
  have fit := product_fits ((PiLp.norm_apply_le (recordArray x) j).trans hx) hcn'
  have he := multiplyCoefficient_error (fractionBits k) pc (x j) (c j) fit
  rw [fractionBits, pow_succ] at he
  change ‖value k (multiplyCoefficient pc (x j) (c j)) - Grid.meaning pc wc (c j) * value k (x j)‖ ≤ _
  rw [mul_comm (Grid.meaning pc wc (c j))]
  exact he.trans_eq (by field_simp)

end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionProductZip
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Adic.shoots_length _root_.OAI.Computability.IntegerMultiplication.Bits.shift_value _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Spindle.plus_acres _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_cons _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_nil _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Preparing a pair of operand streams for the fixed-point product

A length scan supplies a unary repeat count. The machine copies the single
fractional-width ruler once per address and two linear zip passes align the
resulting records in the original address order.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ProductPass

open IntegerMultiplication.Code

variable {I A B : Type} [Codec A] [Codec B]

omit [Codec A] [Codec B] in
private theorem zip_ofFn {n : ℕ} (a : Fin n → A) (b : Fin n → B) :
    (List.ofFn a).zip (List.ofFn b) = List.ofFn (fun i => (a i, b i)) := by
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    simp [List.getElem_zip]

private theorem zipAt (N : I → ℕ) (a : (i : I) → Fin (N i) → A)
    (b : (i : I) → Fin (N i) → B) :
    Task (fun i => size (List.ofFn (a i), List.ofFn (b i)))
      (fun i => send (List.ofFn (a i), List.ofFn (b i)))
      (fun i => send (List.ofFn fun j => (a i j, b i j))) := by
  let arg i : {s : List A × List B // s.1.length = s.2.length} :=
    ⟨(List.ofFn (a i), List.ofFn (b i)), by simp⟩
  simpa only [arg, zip_ofFn] using (zip_spec.on arg)

/-- Pair two operand arrays with the fractional-width header supplied once
in unary. This prepares exactly the tuple order consumed by the grid command. -/
theorem prepare (N w : I → ℕ) (f : I → Tally)
    (a : (i : I) → Fin (N i) → A) (b : (i : I) → Fin (N i) → B)
    (ha : ∀ i j, size (a i j) ≤ w i) (hb : ∀ i j, size (b i j) ≤ w i)
    (hf : ∀ i, size (f i) ≤ w i) :
    Task (fun i => (N i + 1) * (w i + 1))
      (fun i => send (List.ofFn (a i), f i, List.ofFn (b i)))
      (fun i => send (List.ofFn fun j => (a i j, f i, b i j))) := by
  let xs i := List.ofFn (a i)
  let ys i := List.ofFn (b i)
  let fs i := List.ofFn (fun _ : Fin (N i) => f i)
  let bs i := List.ofFn (fun j => (f i, b i j))
  have setup : Easy (fun v : List A × Tally × List B =>
      (v.1, (ruler v.2.2, v.2.1), v.2.2)) := by fun_prop
  have copies := (((generate (X := Tally)).on (fun i => (ruler (ys i), f i))).left
    (fun i => send (ys i))).right (fun i => send (xs i))
  have hfs i : List.replicate (ruler (ys i)).length (f i) = fs i := by
    simp [ys, fs, List.ofFn_const]
  simp only [hfs] at copies
  have inner := (zipAt N (fun i _ => f i) b).right (fun i => send (xs i))
  have outer := zipAt N a (fun i j => (f i, b i j))
  have total := (((setup.on (fun i => (xs i, f i, ys i))).compose copies).compose inner).compose outer
  apply total.bound 20
  intro i
  let budget := (N i + 1) * (w i + 1)
  have hx : size (xs i) ≤ budget := streamSize _ (ha i)
  have hy : size (ys i) ≤ budget := streamSize _ (hb i)
  have hfsz : size (fs i) ≤ budget := streamSize _ (fun _ => hf i)
  have hbs : size (bs i) ≤ 2 * budget := by
    have t := streamSize (fun j => (f i, b i j)) (w := 2 * w i + 1) (by
      intro j; simp only [size_prod]; have := hf i; have := hb i j; omega)
    convert t using 1
    all_goals try with_reducible_and_instances rfl
    unfold budget
    ring
  have hw : w i ≤ budget := by unfold budget; nlinarith
  have hdup : ((ruler (ys i)).length + 1) * size (f i) ≤ budget := by
    simp only [ruler_length, ys, List.length_ofFn]
    exact Nat.mul_le_mul_left _ (Nat.le_succ_of_le (hf i))
  have hf' := hf i
  change size (xs i, f i, ys i) +
    ((send (xs i)).count + ((ruler (ys i)).length + 1) * size (f i)) +
    ((send (xs i)).count + size (fs i, ys i)) + size (xs i, bs i) + 1 ≤ 20 * (budget + 1)
  simp only [size_prod]
  change size (xs i) + (size (f i) + size (ys i) + 1) + 1 +
    (size (xs i) + ((ruler (ys i)).length + 1) * size (f i)) +
    (size (xs i) + (size (fs i) + size (ys i) + 1)) + (size (xs i) + size (bs i) + 1) + 1 ≤ _
  omega

end ProductPass

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionProductHeader
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnFinite _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.born0 _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Cone.lookingZero _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherProgram.lift_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading the fractional precision from an operand stream

A stored real component has length `96*k+5`. The transducer counts in
groups of 96 bits and emits 70 unary symbols for each complete group,
then appends one symbol. Reading a single record suffices for the entire
stream, including when the right operand has the wider coefficient format.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ProductPass

open IntegerMultiplication Code FixedPoint

private theorem counter_length (l : Bits.Word) (s : Fin 96) :
    (machine counter (l,s)).1.length = 70*((s.val+l.length)/96) := by
  induction l generalizing s with
  | nil => simp [machine, Nat.div_eq_of_lt s.isLt]
  | cons x l ih =>
    rw [machine_cons]
    change ((if s.val = 95 then tally 70 else []) ++
      (machine counter (l, ⟨(s.val+1)%96, by omega⟩)).1).length = _
    rw [List.length_append, ih, List.length_cons]
    have := s.isLt
    split_ifs <;> simp only [tally_length, List.length_nil] <;> omega

private theorem readFraction_easy : Easy readFraction := by
  have h := (Iter.leader (X := Dusk.Pair) ([],[])).fstCompose
  have m := (h.pair (Easy.const (0 : Fin 96))).machine (step := counter)
  exact m.fstCompose.compose (by fun_prop : Easy (fun l : Tally => () :: l))

private theorem readFraction_eq {n k : ℕ} (x : Fin n → Record k) (hn : 0 < n) :
    readFraction (List.ofFn (fun j => Dusk.mark (x j))) = tally (fractionBits k) := by
  rw [← recover_tally (readFraction _)]
  congr 1
  simp only [readFraction, List.length_cons, counter_length]
  have head : (List.ofFn (fun j => Dusk.mark (x j))).headD ([],[]) = Dusk.mark (x ⟨0,hn⟩) := by
    cases n with
    | zero => omega
    | succ n => simp [List.ofFn_succ]
  rw [head]
  simp only [Dusk.mark,Dusk.trip_length, componentBits, fractionBits]
  omega

/-- Build the product's header from the first right record. The left and
right lists are separate at entry and remain in their original order. -/
theorem headerFromRight {I : Type} (N k : I → ℕ) (a : I → List Dusk.Pair)
    (b : (i : I) → Fin (N i) → Record (k i)) (hN : ∀ i, 0 < N i) :
    Task (fun i => size (a i, List.ofFn (fun j => Dusk.mark (b i j))))
      (fun i => send (a i, List.ofFn (fun j => Dusk.mark (b i j))))
      (fun i => send (a i, tally (fractionBits (k i)), List.ofFn (fun j => Dusk.mark (b i j)))) := by
  have easy : Easy (fun p : List Dusk.Pair × List Dusk.Pair => (p.1, readFraction p.2, p.2)) :=
    Easy.fst.pair ((Easy.snd.compose readFraction_easy).pair Easy.snd)
  have run := easy.on (fun i => (a i, List.ofFn (fun j => Dusk.mark (b i j))))
  simpa only [readFraction_eq (b _) (hN _)] using run

/-- Bounds for synthesizing the header from two address-ordered arrays.
The right-hand address width `q` can differ from the data width `k`. -/
theorem headerFromArrays {I : Type} (N k q : I → ℕ)
    (a : (i : I) → Fin (N i) → Dusk.Pair) (b : (i : I) → Fin (N i) → Record (q i))
    (C : ℕ) (ha : ∀ i j, size (a i j) ≤ C*(k i+1))
    (hb : ∀ i j, size (Dusk.mark (b i j)) ≤ C*(k i+1)) (hN : ∀ i, 0 < N i) :
    Space.BoundedTask (fun i => (N i+1)*(k i+1)) (fun i => (N i+1)*(k i+1))
      (fun i => send (List.ofFn (a i), List.ofFn fun j => Dusk.mark (b i j)))
      (fun i => send (List.ofFn (a i), tally (fractionBits (q i)), List.ofFn fun j => Dusk.mark (b i j))) := by
  have run := Space.BoundedTask.of_time (headerFromRight N q (fun i => List.ofFn (a i)) b hN)
  have volume i : size (List.ofFn (a i), List.ofFn fun j => Dusk.mark (b i j)) ≤
      (2*C+3)*((N i+1)*(k i+1)) := by
    have hx := streamSize _ (ha i)
    have hy := streamSize _ (hb i)
    rw [size_prod]
    ring_nf at hx hy ⊢
    omega
  apply run.bound (2*C+4) (4*C+7)
  · intro i
    have h := volume i
    ring_nf at h ⊢
    omega
  · intro i
    change size _ + size _ + 1 ≤ _
    have h := volume i
    ring_nf at h ⊢
    omega

end ProductPass

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionProductPass
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherProgram.lift_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical pointwise multiplication of two encoded complex arrays

The inputs have separate address-ordered operand lists and one precision
ruler. Pairing, ruler replication, all signed arithmetic, both fractional
shifts, and the final output copy are charged. The bounded-space execution
reuses the work tapes for every record at a single dispatcher.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ProductPass

open IntegerMultiplication Code FixedPoint

section Adjustment
variable {I : Type} (N k : I → ℕ) (r : I → Tally) (a b : (i : I) → Fin (N i) → Dusk.Pair)

private theorem tupleCap (C : ℕ) (i : I) (j : Fin (N i))
    (ha : size (a i j) ≤ C*(k i+1)) (hb : size (b i j) ≤ C*(k i+1))
    (hr : size (r i) ≤ C*(k i+1)) :
    size (a i j, r i, b i j) ≤ (3*C+2)*(k i+1) := by
  change size (a i j) + (size (r i) + size (b i j) + 1) + 1 ≤ _
  rw [Nat.add_mul, Nat.mul_assoc]
  omega

private theorem prepared (C : ℕ) (ha : ∀ i j, size (a i j) ≤ C*(k i+1))
    (hb : ∀ i j, size (b i j) ≤ C*(k i+1)) (hr : ∀ i, size (r i) ≤ C*(k i+1)) :
    Task (fun i => volume C (N i) (k i)) (fun i => send (List.ofFn (a i), r i, List.ofFn (b i)))
      (fun i => send (tuples N r a b i)) := by
  apply (prepare N (fun i => C*(k i+1)) r a b ha hb hr).mono
  intro i
  unfold volume
  ring_nf
  omega

private theorem queryCap (C : ℕ) (ha : ∀ i j, size (a i j) ≤ C*(k i+1))
    (hb : ∀ i j, size (b i j) ≤ C*(k i+1)) (hr : ∀ i, size (r i) ≤ C*(k i+1)) (i : I) :
    (send (List.ofFn (a i), r i, List.ofFn (b i))).count ≤ volume C (N i) (k i) := by
  change size (_, _, _) ≤ _
  simp only [size_prod, volume]
  have h := hr i
  have hl := streamSize (a i) (ha i)
  have hr := streamSize (b i) (hb i)
  ring_nf at h hl hr ⊢
  omega

private theorem listCap (C : ℕ) (ha : ∀ i j, size (a i j) ≤ C*(k i+1))
    (hb : ∀ i j, size (b i j) ≤ C*(k i+1)) (hr : ∀ i, size (r i) ≤ C*(k i+1)) (i : I) :
    size (tuples N r a b i) ≤ volume C (N i) (k i) := by
  apply (streamSize _ (fun j => tupleCap N k r a b C i j (ha i j) (hb i j) (hr i))).trans
  unfold volume
  ring_nf
  omega

private theorem outputCap (C : ℕ)
    (hout : ∀ i j, size (Grid.adjust (a i j, r i, b i j)) ≤ C*(k i+1)) (i : I) :
    size ((tuples N r a b i).map Grid.adjust) ≤ volume C (N i) (k i) := by
  simp only [tuples, List.map_ofFn, Function.comp_def]
  apply (streamSize _ (hout i)).trans
  unfold volume
  ring_nf
  omega

private theorem adjustmentBudget (C : ℕ) (ha : ∀ i j, size (a i j) ≤ C*(k i+1))
    (hb : ∀ i j, size (b i j) ≤ C*(k i+1)) (hr : ∀ i, size (r i) ≤ C*(k i+1))
    (hout : ∀ i j, size (Grid.adjust (a i j, r i, b i j)) ≤ C*(k i+1))
    (hN : ∀ i, N i = 2^(k i)) :
    ∃ (W : I → ℕ) (D : ℕ),
      (∀ i z, z ∈ tuples N r a b i →
        GridTask.recordCost (size z) + size (Grid.adjust z) + 1 ≤ W i) ∧
      (∀ i, volume C (N i) (k i) + N i * W i + 1 ≤ D*((N i+1)*GridTask.recordCost (k i))) ∧
      (∀ i, volume C (N i) (k i) + W i + 1 ≤ D*((N i+1)*(k i+1))) := by
  obtain ⟨d, hd⟩ := GridTask.recordCost_scale (3*C+2)
  let W i := (d+C+1)*GridTask.recordCost (k i)
  have hlocal i (z) (hz : z ∈ tuples N r a b i) :
      GridTask.recordCost (size z) + size (Grid.adjust z) + 1 ≤ W i := by
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hz
    have hc := GridTask.width_le_recordCost (k i)
    have ht := hd (k i) _ (tupleCap N k r a b C i j (ha i j) (hb i j) (hr i))
    have h := (hout i j).trans (Nat.mul_le_mul_left C hc)
    unfold W
    simp only [Nat.add_mul, one_mul]
    omega
  refine ⟨W, (4*C+6)+(d+C+1)+1, hlocal, ?_, ?_⟩
  · intro i
    let t := (N i+1)*GridTask.recordCost (k i)
    have ht : 1 ≤ t := by change 0 < (N i+1)*GridTask.recordCost (k i); unfold GridTask.recordCost; positivity
    have hV : volume C (N i) (k i) ≤ (4*C+6)*t :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (GridTask.width_le_recordCost _))
    have hW : N i * W i ≤ (d+C+1)*t := by
      change N i * ((d+C+1)*_) ≤ (d+C+1)*((N i+1)*_)
      rw [Nat.mul_left_comm]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    change _ ≤ ((4*C+6)+(d+C+1)+1)*t
    rw [show ((4*C+6)+(d+C+1)+1)*t = (4*C+6)*t + (d+C+1)*t + t by ring]
    omega
  · intro i
    let v := (N i+1)*(k i+1)
    have hv : 1 ≤ v := by change 0 < (N i+1)*(k i+1); positivity
    have hk : k i + 1 ≤ 2^(k i) := Nat.lt_two_pow_self
    have hlog : Nat.clog 2 (k i+1) ≤ k i := Nat.clog_le_of_le_pow hk
    have hc : GridTask.recordCost (k i) ≤ v := by
      unfold GridTask.recordCost v
      rw [Nat.mul_comm, hN]
      exact Nat.mul_le_mul_right _ (by omega)
    have hw : W i ≤ (d+C+1)*v := Nat.mul_le_mul_left _ hc
    change (4*C+6)*v + W i + 1 ≤ ((4*C+6)+(d+C+1)+1)*v
    rw [show ((4*C+6)+(d+C+1)+1)*v = (4*C+6)*v + (d+C+1)*v + v by ring]
    omega

/-- A single framed command for use inside longer transform executions. -/
theorem adjustBoundedTask (C : ℕ) (ha : ∀ i j, size (a i j) ≤ C*(k i+1))
    (hb : ∀ i j, size (b i j) ≤ C*(k i+1)) (hr : ∀ i, size (r i) ≤ C*(k i+1))
    (hout : ∀ i j, size (Grid.adjust (a i j, r i, b i j)) ≤ C*(k i+1))
    (hN : ∀ i, N i = 2^(k i)) :
    Space.BoundedTask (fun i => (N i+1)*GridTask.recordCost (k i))
      (fun i => (N i+1)*(k i+1)) (fun i => send (List.ofFn (a i), r i, List.ofFn (b i)))
      (fun i => send (List.ofFn fun j => Grid.adjust (a i j, r i, b i j))) := by
  obtain ⟨W,D,hlocal,ht,hs⟩ := adjustmentBudget N k r a b C ha hb hr hout hN
  let xs := tuples N r a b
  let V i := volume C (N i) (k i)
  let Z := (i : I) × Fin (xs i).length
  let arg (v : Z) := (xs v.1)[v.2.val]
  have hw i z (hz : z ∈ xs i) : GridTask.recordCost (size z) ≤ W i := by
    have := hlocal i z hz
    omega
  have call := (GridTask.adjustTask.on arg).mono (fun v => hw v.1 _ (List.getElem_mem _))
  have run := Space.BoundedTask.mapping xs Grid.adjust V W call (listCap N k r a b C ha hb hr)
    (outputCap N k r a b C hout) (fun i z hz => by
      have := GridTask.width_le_recordCost (size z)
      have := hw i z hz
      omega)
  have full := (Space.BoundedTask.of_time (prepared N k r a b C ha hb hr)).compose run
  simp only [xs, tuples, List.length_ofFn, List.map_ofFn, Function.comp_def] at full
  apply full.bound (3*D+2) (2*D+2)
  · intro i
    have h := ht i
    have hn : N i ≤ V i := by unfold V volume; ring_nf; omega
    change V i + N i*W i + 1 ≤ _ at h
    change V i + (V i + N i*(W i+1)) + 1 ≤ _
    rw [Nat.mul_add, Nat.mul_one]
    generalize (N i+1)*GridTask.recordCost (k i) = T at *
    ring_nf at h ⊢
    omega
  · intro i
    have h := hs i
    change V i + W i + 1 ≤ _ at h
    have hq := queryCap N k r a b C ha hb hr i
    change _ ≤ V i at hq
    change max (_ + V i) (V i + W i) + 1 ≤ _
    generalize (N i+1)*(k i+1) = S at h ⊢
    ring_nf at h ⊢
    omega
end Adjustment

variable {I : Type} (N k : I → ℕ) (x y : (i : I) → Fin (N i) → Record (k i))

/-- Framed multiplication from the two operand streams alone. The machine
derives its fractional header from the right operand, whose record width
can differ from that of the left data records. -/
theorem adjustSeparate (q : I → ℕ) (a : (i : I) → Fin (N i) → Dusk.Pair)
    (b : (i : I) → Fin (N i) → Record (q i)) (C : ℕ)
    (ha : ∀ i j, size (a i j) ≤ C*(k i+1))
    (hb : ∀ i j, size (Dusk.mark (b i j)) ≤ C*(k i+1))
    (hr : ∀ i, size (tally (fractionBits (q i))) ≤ C*(k i+1))
    (hout : ∀ i j, size (Grid.adjust (a i j, tally (fractionBits (q i)), Dusk.mark (b i j)))
      ≤ C*(k i+1)) (hN : ∀ i, N i = 2^(k i)) :
    Space.BoundedTask (fun i => (N i+1)*GridTask.recordCost (k i)) (fun i => (N i+1)*(k i+1))
      (fun i => send (List.ofFn (a i), List.ofFn fun j => Dusk.mark (b i j)))
      (fun i => send (List.ofFn fun j => Grid.adjust (a i j, tally (fractionBits (q i)), Dusk.mark (b i j)))) := by
  have head := headerFromArrays N k q a b C ha hb (fun i => hN i ▸ Nat.two_pow_pos _)
  have run := adjustBoundedTask N k (fun i => tally (fractionBits (q i))) a
    (fun i j => Dusk.mark (b i j)) C ha hb hr hout hN
  apply (head.compose run).bound 2 1
  · intro i
    have := Nat.mul_le_mul_left (N i+1) (GridTask.width_le_recordCost (k i))
    omega
  · simp

end ProductPass

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionMixedPass
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Time, visited cells and accuracy of a guarded phase application pass

The coefficient stream is supplied in lexicographic order on the wider guard
grid. The data need no conversion to that width.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section

namespace FixedPoint

open IntegerMultiplication Code

variable {I : Type} (k : I → ℕ)

variable (x : (i : I) → PhaseAddress k i → Record (k i))
    (c : (i : I) → PhaseAddress k i → Record (guardedK (k i)))

private theorem marked_bounds (i : I) (j : PhaseAddress k i) :
    size (Dusk.mark (x i j)) ≤ 800*(k i+1) ∧ size (Dusk.mark (c i j)) ≤ 800*(k i+1) ∧
      size (tally (fractionBits (guardedK (k i)))) ≤ 800*(k i+1) := by
  rw [record_size, record_size, size_tally, tally, List.length_replicate]
  unfold guardedK fractionBits
  omega

/-- A version accepting the two streams directly. A finite-state transducer
derives the guard precision from the width of the first coefficient. -/
theorem phasePassSeparate : Space.BoundedTask (fun i => (2^k i+1)*GridTask.recordCost (k i))
    (fun i => (2^k i+1)*(k i+1))
    (fun i => send (List.ofFn fun j => Dusk.mark (x i j), List.ofFn fun j => Dusk.mark (c i j)))
    (phasePassReply k x c) := by
  have run := ProductPass.adjustSeparate (fun i => 2^k i) k (fun i => guardedK (k i))
    (fun i j => Dusk.mark (x i j)) c 800 (fun i j => (marked_bounds k x c i j).1)
    (fun i j => (marked_bounds k x c i j).2.1)
    (fun i => (marked_bounds k x c i ⟨0, by positivity⟩).2.2)
    (fun i j => by rw [multiplyCoefficient_encoding, record_size]; omega) (fun _ => rfl)
  unfold phasePassReply
  simpa only [phaseOutput, multiplyCoefficient_encoding] using run

end FixedPoint

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionTensorPass
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A tensor diagonal from its local tables

A single framed program expands all the tensor coefficients and consumes that
stream in a mixed-width product pass. The exact diagonal entries below are
ordered by the same lexicographic address traversal as the tape.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace FixedPoint

open IntegerMultiplication Code PhaseStream

variable {I α : Type} (k d : I → ℕ) (t : I → ℕ → List α)
    (store : (i : I) → α → Record (guardedK (k i)))
    (x : (i : I) → PhaseAddress k i → Record (k i))

/-- The emitted data array approximates exactly the tensor of the unit phases
in the local tables. The time includes construction of every coefficient and
the peak space covers both streamed arrays and the scalar multiplier's scratch. -/
theorem tensorPass (ideal : I → α → ℂ) (hk : ∀ i, 1 ≤ k i)
    (hd : ∀ i, d i ≤ k i) (ht : ∀ i j, j < d i → 2 ≤ (t i j).length)
    (hbox : ∀ i, ((List.range (d i)).map (fun j => (t i j).length)).prod = 2 ^ k i)
    (hunit : ∀ i j, j < d i → ∀ a ∈ t i j, ‖ideal i a‖ = 1)
    (herr : ∀ i j, j < d i → ∀ a ∈ t i j,
      ‖value _ (store i a) - ideal i a‖ ≤ 1 / (2 : ℝ) ^ (70 * guardedK (k i)))
    (hx : ∀ i, ‖recordArray (x i)‖ ≤ (2 : ℝ)^(13*k i)) :
    ∃ (out : (i : I) → PhaseAddress k i → Record (k i))
      (phase : (i : I) → PhaseAddress k i → ℂ) (hu : ∀ i j, ‖phase i j‖ = 1),
      (∀ i, List.ofFn (phase i) =
        (addresses ((List.range (d i)).map (t i))).map (fun xs => (xs.map (ideal i)).prod)) ∧
      Space.BoundedTask (fun i => (2^k i+1)*GridTask.recordCost (k i))
        (fun i => (2^k i+1)*(k i+1)) (tensorPassQuery k d t store x)
        (fun i => send (List.ofFn fun j => Dusk.mark (out i j))) ∧
      ∀ i, ‖recordArray (out i) - phaseLayerIsometry (phase i) (hu i) (recordArray (x i))‖ ≤
        1 / (2 : ℝ)^(50*k i) := by
  let records i := phaseStreamRecords (k i) (t i) (store i) (d i)
  let targets i := (addresses ((List.range (d i)).map (t i))).map (fun xs => (xs.map (ideal i)).prod)
  have hr i : (records i).length = 2 ^ k i := (phaseStreamRecords_count ..).trans (hbox i)
  obtain ⟨⟨run,_⟩,matchRows⟩ := physicalPhaseStream k d t store ideal hd ht hunit herr
  change ∀ i, List.Forall₂ _ (records i) (targets i) at matchRows
  have hp i : (targets i).length = 2 ^ k i := (matchRows i).length_eq.symm.trans (hr i)
  let coeff i := indexed (records i) (hr i)
  let phase i := indexed (targets i) (hp i)
  have hu i j : ‖phase i j‖ = 1 := by
    have hmem : phase i j ∈ targets i := List.getElem_mem _
    obtain ⟨xs,hs,rfl'⟩ := List.mem_map.mp hmem
    rw [← rfl']
    apply norm_tensor_entry _ _ _ hs
    intro table htable a ha
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp htable
    exact hunit i l (List.mem_range.mp hl) a ha
  refine ⟨phaseOutput k x coeff, phase, hu, fun i => ofFn_indexed .., ?_, ?_⟩
  · let data i := send (List.ofFn fun j => Dusk.mark (x i j))
    let raw i := send (prefixWords (records i))
    let formed i := Tree.fork (data i) (raw i)
    have endpt i : formed i = send (List.ofFn (fun j => Dusk.mark (x i j)), List.ofFn (fun j => Dusk.mark (coeff i j))) := by
      dsimp only [formed, data, raw, prefixWords]
      have he : (records i).map Dusk.mark = List.ofFn (fun j => Dusk.mark (coeff i j)) := calc
        _ = (List.ofFn (coeff i)).map Dusk.mark := congrArg _ (ofFn_indexed ..).symm
        _ = _ := List.map_ofFn
      rw [he]
      rfl
    have generate := run.right data
    have app := phasePassSeparate k x coeff
    rw [← funext endpt] at app
    have both := generate.compose app
    unfold tensorPassQuery
    apply both.bound 1000 1000
    · intro i
      have hw := ProductPass.streamSize (fun j => Dusk.mark (x i j))
        (fun j => (record_size _ _).le)
      change size (List.ofFn _) ≤ _ at hw
      have hc := GridTask.width_le_recordCost (k i)
      change (data i).count + (records i).length * _ + _ + 1 ≤ _
      change (data i).count ≤ _ at hw
      rw [hr]
      nlinarith only [hw, Nat.mul_le_mul_left (2 ^ k i + 1) hc,
        Nat.one_le_pow (k i) 2 (by decide), hc, Nat.zero_le (2 ^ k i)]
    · intro i
      have hw := ProductPass.streamSize (fun j => Dusk.mark (x i j))
        (fun j => (record_size _ _).le)
      change (data i).count ≤ _ at hw
      change max ((records i).length * (k i+1) + GridTask.recordCost (k i) +
        (data i).count) _ + 1 ≤ _
      apply (Nat.add_le_add_right (max_le (b := (2^k i+1)*(k i+1))
        (c := 999*((2^k i+1)*(k i+1)+1)) ?_ ?_) 1).trans (by omega)
      · rw [hr]
        have hscratch := phasePeak_on_box (k i)
        nlinarith only [hw, hscratch, Nat.zero_le (2^k i * (k i+1))]
      · omega
  · intro i
    apply applyPhase_error (hk i) (Fintype.card_fin _) _ _ _ (hu i) (hx i)
    exact fun j => indexed_rel (matchRows i) (hr i) j

end FixedPoint

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionGridBlockPass
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The tensor phase pass in the physical order of synchronized blocks -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace FixedPoint

open IntegerMultiplication Code BoxFin SynchronizedBlocks PhaseStream ShortFourier

/-- The list of programmed phases is the exact block diagonal in global
array order. This equality fixes the orientation even for nonuniform block
widths and for the extended final block. -/
theorem synchronizedPhase_order {α : Type*} {k l : ℕ} {b : List (ℕ × ℕ)}
    (hb : BoxShape.Valid k l b) (hd : 4 ≤ b.length)
    (v : ∀ j, Fin (blockRadix b j) → α) (ideal : α → ℂ)
    (phase : ∀ j, BlockAddress (BoxAxis b) j → ℂ) (hmatch : blockLabelsMatch hb v ideal phase) :
    List.ofFn (blockCoefficient hb hd phase) =
      (addresses ((List.range (b.length/4)).map (radixTable v))).map (fun xs => (xs.map ideal).prod) := by
  let _ := modulus_neZero hb
  let labels := (addresses ((List.range (b.length/4)).map (radixTable v))).map (fun xs => (xs.map ideal).prod)
  have hlen : labels.length = 2^k := by
    dsimp [labels]
    rw [List.length_map, length_addresses, List.map_map]
    exact (radixTable_count v).trans (prod_blockRadix hb hd)
  apply List.ext_getElem
  · simpa only [List.length_ofFn] using hlen.symm
  intro t ht hu
  let pos : Fin (2^k) := ⟨t, by simpa only [List.length_ofFn] using ht⟩
  let x := (recordIndex hb).symm pos
  let loc j := regroup hd (BoxAxis b) x j
  have hr := recordIndex_blockRank hb hd x
  change (recordIndex hb x).val = CRT.rank (blockRadix b) (fun j => (blockAddressRank hb j (loc j)).val) at hr
  have eq := radixTable_coefficient v ideal (fun j => blockAddressRank hb j (loc j))
  rw [← hr, show recordIndex hb x = pos from Equiv.apply_symm_apply ..] at eq
  change labels[t]? = some _ at eq
  rw [List.getElem?_eq_getElem hu, Option.some.injEq] at eq
  simp only [List.getElem_ofFn]
  change (∏ j, phase j (loc j)) = labels[t]
  rw [eq]
  apply Finset.prod_congr rfl
  exact fun j _ => (hmatch j (loc j)).symm

/-- Applying the block diagonal by the prefix multiplier is a single uniform
tape program. Its resource bounds and local error refer to the data array
in the original physical order. -/
theorem synchronizedPhasePass {I α : Type} (k l : I → ℕ) (b : I → List (ℕ × ℕ))
    (hb : ∀ i, BoxShape.Valid (k i) (l i) (b i)) (hd : ∀ i, 4 ≤ (b i).length)
    (v : ∀ i j, Fin (blockRadix (b i) j) → α) (ideal : I → α → ℂ)
    (phase : ∀ i j, BlockAddress (BoxAxis (b i)) j → ℂ)
    (hmatch : ∀ i, blockLabelsMatch (hb i) (v i) (ideal i) (phase i))
    (store : (i : I) → α → Record (guardedK (k i)))
    (hunit : ∀ i j q, ‖ideal i (v i j q)‖ = 1)
    (herr : ∀ i j q, ‖value _ (store i (v i j q)) - ideal i (v i j q)‖ ≤
      1 / (2 : ℝ)^(70 * guardedK (k i)))
    (x : (i : I) → Fin (2^k i) → Record (k i)) (hk : ∀ i, 1 ≤ k i)
    (hx : ∀ i, ‖recordArray (x i)‖ ≤ (2 : ℝ)^(13*k i)) :
    ∃ (out : (i : I) → Fin (2^k i) → Record (k i))
      (hu : ∀ i z, ‖blockCoefficient (hb i) (hd i) (phase i) z‖ = 1),
      Space.BoundedTask (fun i => (2^k i+1)*GridTask.recordCost (k i))
        (fun i => (2^k i+1)*(k i+1))
        (tensorPassQuery k (fun i => (b i).length/4) (fun i => radixTable (v i)) store x)
        (fun i => send (List.ofFn fun z => Dusk.mark (out i z))) ∧
      ∀ i, ‖recordArray (out i) -
        phaseLayerIsometry (blockCoefficient (hb i) (hd i) (phase i)) (hu i) (recordArray (x i))‖ ≤
          1 / (2 : ℝ)^(50*k i) := by
  have row_mem {i : I} {t : ℕ} (ht : t < (b i).length/4) {a : α} (ha : a ∈ radixTable (v i) t) :
      ∃ j q, v i j q = a := by
    obtain ⟨j,r⟩ := radixTable_row (v i) ht
    exact ⟨j, List.mem_ofFn.mp (r ▸ ha)⟩
  obtain ⟨out, generated, unit, order, program, accurate⟩ :=
    tensorPass k (fun i => (b i).length/4) (fun i => radixTable (v i)) store x ideal hk
      (fun i => by have H := (hb i).axisCount; have := Nat.div_le_self (k i) (l i); omega)
      (fun i j hj => by
        obtain ⟨a,eqn⟩ := radixTable_row (v i) hj
        rw [eqn, List.length_ofFn]
        exact (blockRadix_bounds (hb i) a).1)
      (fun i => (radixTable_count _).trans (prod_blockRadix (hb i) (hd i)))
      (fun i _ ht _ ha => by obtain ⟨j,q,rfl⟩ := row_mem ht ha; exact hunit i j q)
      (fun i _ ht _ ha => by obtain ⟨j,q,rfl⟩ := row_mem ht ha; exact herr i j q) hx
  have ident : generated = fun i => blockCoefficient (hb i) (hd i) (phase i) := by
    funext i
    apply List.ofFn_injective
    exact (order i).trans (synchronizedPhase_order (hb i) (hd i) _ _ _ (hmatch i)).symm
  subst generated
  exact ⟨out,unit,program,accurate⟩

end FixedPoint

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionGridTableInput
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.FixedPoint.coefficientWords_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherProgram.lift_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # From raw local coefficient tables to the phase-extension input

The packet contains two unary rulers followed by the ordered list of raw
coefficient tables. The program copies the fractional ruler into each local
coefficient and constructs the one-element prefix containing the fixed-point
encoding of one.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedPoint

open IntegerMultiplication Code

private theorem seededPacket_easy : Easy seededPacket := by
  unfold seededPacket
  fun_prop

private theorem attachHeaders :
    Computes headerCost (fun p : Tally × List (List Dusk.Pair) =>
      p.2.map fun r => r.map fun x => (p.1, x)) := by
  have rows := Cartesian.broadcastLeft (X := Tally) (Y := List Dusk.Pair)
  have words := (Cartesian.broadcastLeft (X := Tally) (Y := Dusk.Pair)).mapping
  have run := rows.compose (words.on (fun p : Tally × List (List Dusk.Pair) =>
    p.2.map fun r => (p.1, r)))
  apply run.conform (fun _ => rfl) (fun _ => rfl)
  intro p
  simp only [List.map_map, Function.comp_def]

private theorem seedMark (k : ℕ) :
    encodeDigit ([true], tally (fractionBits k), tally (componentBits k + 1)) =
      Dusk.mark (digitRecord k 1) := by
  exact encodeDigit_eq (k := k) [true]
    (show 1 ≤ 2 ^ (13*k) from Nat.one_le_pow _ _ (by decide))

/-- A single traversal of the supplied packet followed by the two ruler broadcasts. -/
private theorem rawPacketRun {I : Type*} (k : I → ℕ)
    (rows : (i : I) → List (List (Record (k i)))) :
    let p i := rawPhasePacket (fractionBits (k i)) (rows i)
    Task (fun i => size (p i) + headerCost ((p i).1.1, (p i).2))
      (fun i => send (p i))
      (fun i => .fork
        (send ((rows i).map fun r => r.map fun x => (tally (fractionBits (k i)), Dusk.mark x)))
        (send [Dusk.mark (digitRecord (k i) 1)])) := by
  dsimp only
  let p i := rawPhasePacket (fractionBits (k i)) (rows i)
  let r i := ((p i).1.1, (p i).2)
  have attach := (attachHeaders.on r).left (fun i => send (seededPacket (p i)).2)
  have run := (seededPacket_easy.on p).compose attach
  refine run.conform (fun _ => rfl) (fun _ => rfl) ?_
  intro i
  simp only [r, p, seededPacket, rawPhasePacket, List.map_map, Function.comp_def, seedMark]

private theorem rawSize {w : ℕ} (r : List (Dusk.Grain w)) :
    size (r.map Dusk.mark) ≤ 10 * (r.length * (w + 1)) + 1 := by
  induction r with
  | nil => simp
  | cons x r ih =>
    simp only [List.map_cons, size_cons, Dusk.volume, List.length_cons, Nat.succ_mul]
    omega

private theorem rawPacketCost {w f : ℕ} (rows : List (List (Dusk.Grain w))) (hf : f ≤ w+1) :
    let p := rawPhasePacket f rows
    2 * size p + headerCost (p.1.1, p.2) + 1 ≤ 100 * (rowUnits rows * (w+1)) := by
  dsimp only
  induction rows with
  | nil =>
    simp only [rawPhasePacket, List.map_nil, size_prod, size_tally, tally_length,
      size_nil, headerCost, List.length_nil, costSum_nil, rowUnits, List.sum_nil,
      Nat.zero_add, Nat.one_mul]
    omega
  | cons x xs ih =>
    simp only [rawPhasePacket, List.map_cons, size_prod, size_tally, tally_length,
      size_cons, headerCost, List.length_cons, List.length_map, costSum_cons, rowUnits,
      List.sum_cons] at ih ⊢
    have hx := rawSize x
    have hh : x.length * (2 * f + 1) ≤ 3 * (x.length * (w + 1)) := by
      have it := Nat.mul_le_mul_left x.length (show 2*f+1 ≤ 3*(w+1) by omega)
      nlinarith only [it]
    simp only [Nat.add_mul, Nat.one_mul] at *
    omega

private theorem rowUnits_le_prod {α : Type*} (rows : List (List α))
    (hrows : ∀ r ∈ rows, 2 ≤ r.length) :
    0 < (rows.map List.length).prod ∧ rowUnits rows ≤ 3 * (rows.map List.length).prod := by
  induction rows with
  | nil => simp [rowUnits]
  | cons r rows ih =>
    obtain ⟨pos, sum⟩ := ih (fun s hs => hrows s (List.mem_cons_of_mem _ hs))
    have h := hrows r List.mem_cons_self
    simp only [List.map_cons, List.prod_cons]
    refine ⟨Nat.mul_pos (by omega) pos, ?_⟩
    have len := Nat.mul_le_mul_left (r.length - 1) pos
    have decomp := Nat.sub_add_cancel (by omega : 1 ≤ r.length)
    have eq := congrArg (· * (rows.map List.length).prod) decomp
    simp only [Nat.add_mul, Nat.one_mul] at eq
    simp only [rowUnits, List.map_cons, List.sum_cons] at sum ⊢
    omega

/-- With at least two entries per supplied table, preparing all table packets
and the unit prefix costs linear time and space in the final number of records
times their precision. The empty list of tables has final record count one. -/
theorem phaseTableInput_bounded {I : Type*} (k : I → ℕ)
    (rows : (i : I) → List (List (Record (guardedK (k i)))))
    (hrows : ∀ i r, r ∈ rows i → 2 ≤ r.length) :
    let V i := ((rows i).map List.length).prod * (k i + 1)
    Space.BoundedTask V V
      (fun i => phaseTablePacket (guardedK (k i)) (rows i))
      (fun i => phaseTableSeed (guardedK (k i)) (rows i)) := by
  have run := Space.BoundedTask.of_time (rawPacketRun (fun i => guardedK (k i)) rows)
  have bound (i : I) := rawPacketCost (w := componentBits (guardedK (k i)))
    (f := fractionBits (guardedK (k i))) (rows i)
    (show fractionBits (guardedK (k i)) ≤ componentBits (guardedK (k i))+1 by
      unfold fractionBits componentBits
      omega)
  have total (i : I) := (rowUnits_le_prod (rows i) (hrows i)).2
  have final (i : I) : 100 * (rowUnits (rows i) * (componentBits (guardedK (k i))+1)) ≤
      90000 * (((rows i).map List.length).prod * (k i + 1)) := by
    have hw : componentBits (guardedK (k i))+1 ≤ 300*(k i+1) := by
      unfold componentBits guardedK
      omega
    have hh := Nat.mul_le_mul (total i) hw
    nlinarith only [hh]
  let packet (i : I) := rawPhasePacket (w := componentBits (guardedK (k i)))
    (fractionBits (guardedK (k i))) (rows i)
  apply run.bound 90000 90000
  · intro i
    have h := (bound i).trans (final i)
    change 2*size (packet i) + headerCost ((packet i).1.1, (packet i).2) + 1 ≤ _ at h
    change size (packet i) + headerCost ((packet i).1.1, (packet i).2) + 1 ≤ _
    omega
  · intro i
    have h := (bound i).trans (final i)
    change 2*size (packet i) + headerCost ((packet i).1.1, (packet i).2) + 1 ≤ _ at h
    change size (packet i) + (size (packet i) + headerCost ((packet i).1.1, (packet i).2)) + 1 ≤ _
    omega

/-- In coordinate order the physical output is exactly the encoded input of
the framed phase-extension passes. -/
theorem phaseTableInput_indexed {I : Type*} (k d : I → ℕ)
    (t : (i : I) → ℕ → List (Record (guardedK (k i))))
    (ht : ∀ i j, j < d i → 2 ≤ (t i j).length) :
    let V i := ((List.range (d i)).map (fun j => (t i j).length)).prod * (k i + 1)
    Space.BoundedTask V V
      (fun i => phaseTablePacket (guardedK (k i)) ((List.range (d i)).map (t i)))
      (fun i => .fork
        (send ((List.range (d i)).map fun j => tableWords (fractionBits (guardedK (k i))) (t i j)))
        (send (prefixWords [digitRecord (guardedK (k i)) 1]))) := by
  have run := phaseTableInput_bounded k (fun i => (List.range (d i)).map (t i))
    (fun i r hr => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
      exact ht i j (List.mem_range.mp hj))
  apply run.conform (fun _ => by simp [List.map_map, Function.comp_def])
    (fun _ => by simp [List.map_map, Function.comp_def]) (fun _ => rfl)
  intro i
  simp [phaseTableSeed, prefixWords, tableWords, List.map_map, Function.comp_def]

end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionPairRealization
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Polynomial-tape implementation of the rational local phase tables

P192's binary integer programs evaluate rational expressions while retaining
a positive denominator. The scaled square root adds a binary integer division
and one call to the P192 integer square root before the final rescaling.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhaseTable

open IntegerMultiplication IntegerMultiplication.Brief IntegerMultiplication.Strip
  IntegerMultiplication.Staff IntegerMultiplication.Carry

variable {J : Type} {r : Regime J}

namespace RatRealized

variable {x y : J → ℚ}

theorem positiveDiv (h : RatRealized r x) (k : RatRealized r y) (hy : ∀ j, 0 < y j) :
    RatRealized r (fun j ↦ x j / y j) := by
  simpa only [RatRealized, Rat.cast_div] using h.ratio k (fun j ↦ by exact_mod_cast hy j)

theorem powTwo (p : J → ℕ) (hp : Realizes r p) : RatRealized r (fun j ↦ 2 ^ p j) := by
  simpa only [RatRealized, Rat.cast_pow, Rat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat] using
    Blot.natural ((Figure.natural (r := r) 2).repeated hp)

end RatRealized

end PhaseTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionScaledChirp
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.FixedPoint.coefficientWords_length _root_.OAI.Computability.NearSquareRoot.FixedPoint.extendTable_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Preparing the scaled chirp multiplier as a rational pair

The scalar compression factor is the imaginary part of the primitive root of
order 516. The normalized Bluestein sum and this one fixed-angle root can
both be passed as finite dyadic records.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhaseTable

open IntegerMultiplication Code Grid Strip Staff Carry Dusk Brief

theorem grainRat_value (p : ℕ) {w : ℕ} (x : Grain w) :
    toComplex (grainRat p x) = meaning p w x := by
  have h : (2 : ℂ) ^ p = (((2 : ℝ)^p : ℝ) : ℂ) := by push_cast; rfl
  rw [meaning, h]
  apply Complex.ext
  · rw [Complex.div_ofReal_re]; simp [grainRat, toComplex, toC]
  · rw [Complex.div_ofReal_im]; simp [grainRat, toComplex, toC]

theorem grainRat_realized {J : Type} {s : Regime J} {p w : J → ℕ} (P : Realizes s p)
    (x : (i : J) → Grain (w i)) (built : s.Has (fun i ↦ mark (x i))) :
    PairRealized s (fun i ↦ grainRat (p i) (x i)) := by
  let c (i : J) := Grid.disp (mark (x i))
  have C : s.Has c := built.ez Grid.disp_easy
  have re : Signed s (fun i ↦ (aspect (x i)).re) :=
    ⟨fun i ↦ (c i).1, C.ez Easy.fst, fun i ↦ congrArg QuadraticAlgebra.re (pullG (x i))⟩
  have im : Signed s (fun i ↦ (aspect (x i)).im) :=
    ⟨fun i ↦ (c i).2, C.ez Easy.snd, fun i ↦ congrArg QuadraticAlgebra.im (pullG (x i))⟩
  have ratio (f : J → ℤ) (hf : Signed s f) :
      RatRealized s (fun i ↦ (f i : ℚ) / 2 ^ p i) := by
    apply RatRealized.positiveDiv _ (RatRealized.powTwo p P) (fun _ ↦ by positivity)
    simpa only [RatRealized, Rat.cast_intCast] using Blot.integer hf
  exact ⟨ratio _ re, ratio _ im⟩

end PhaseTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionPreparedGrid
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Cone.lookingZero _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.FixedPoint.coefficientWords_length _root_.OAI.Computability.NearSquareRoot.FixedPoint.extendTable_length _root_.OAI.Computability.NearSquareRoot.FixedPoint.value_seed _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.cast_massNat _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.ceil_mass _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherProgram.lift_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Emitting prepared phase coefficients on the streamed multiplier's grid -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhaseTable

open IntegerMultiplication Code Grid Dusk Strip Staff Brief Star Carry FixedPoint

variable {J : Type} {s : Regime J}

private theorem integerPart {x : J → ℝ} (h : Blot s x) :
    ∃ v : J → S, s.Has v ∧ ∀ j, |(whole (v j) : ℝ) - x j| ≤ 1 := by
  obtain ⟨a,p,pos,val⟩ := h.ticket
  refine ⟨_, p.thenDo quotientP, fun j ↦ ?_⟩
  rw [← val]
  exact sq_close _ _ (pos j)

/-- Componentwise truncation moves a complex point by at most three halves
of a grid unit. This leaves room for the error in the phase supplied to it. -/
private theorem truncatePair (x : J → ℂ) (h : Curve s x) (f : J → ℕ) (F : Realizes s f) :
    ∃ v : J → Coef, s.Has v ∧ ∀ j, ‖toC (content (v j)) - x j * 2^(f j)‖ ≤ 3 / 2 := by
  have scale : Curve s (fun j ↦ (2 : ℂ)^(f j)) := by
    have h' := Curve.real (Blot.natural ((Figure.natural (r := s) 2).repeated F))
    push_cast at h'
    exact h'
  obtain ⟨re,im⟩ := h.mul scale
  obtain ⟨v,hv,ev⟩ := integerPart re
  obtain ⟨u,hu,eu⟩ := integerPart im
  refine ⟨fun j ↦ (v j,u j), hv.pair hu, fun j ↦ ?_⟩
  let d := toC (content (v j,u j)) - x j * 2 ^ f j
  have dr : |d.re| ≤ 1 := by simpa [d, toC, content] using ev j
  have di : |d.im| ≤ 1 := by simpa [d, toC, content] using eu j
  have sq := Complex.sq_norm d
  rw [Complex.normSq_apply] at sq
  have sr := sq_le_sq' (abs_le.mp dr).1 (abs_le.mp dr).2
  have si := sq_le_sq' (abs_le.mp di).1 (abs_le.mp di).2
  change ‖d‖ ≤ 3 / 2
  nlinarith

/-- A unit-modulus phase available at three extra accuracy bits can be emitted
in the exact signed-word width and precision consumed by the prefix pass. -/
theorem Prepared.toRecord {g : J → ℕ} {z : J → ℂ} (G : Realizes s g)
    (unit : ∀ j, ‖z j‖ = 1) (phase : Prepared s (fun j ↦ 70*g j + 3) z) :
    ∃ output : (j : J) → Record (g j), s.Has (fun j ↦ mark (output j)) ∧
      ∀ j, ‖FixedPoint.value (g j) (output j) - z j‖ ≤ 1/(2:ℝ)^(70*g j) := by
  obtain ⟨input, built, err⟩ := phase
  let n j := 70 * g j
  let w j := componentBits (g j)
  let f j := fractionBits (g j)
  have N : Realizes s n := (Realizes.fix 70).times G
  have W : Realizes s w := ((Realizes.fix 96).times G).plus (.fix 4)
  have F : Realizes s f := N.plus (.fix 1)
  let x j := meaning (n j + 3 + 2) (n j + 3 + 5) (input j)
  have hx : Curve s x := by
    have hrat := grainRat_realized ((N.plus (.fix 3)).plus (.fix 2)) input built
    have hc : Curve s (fun j ↦ toComplex (grainRat (n j+3+2) (input j))) := hrat
    simpa only [x, grainRat_value] using hc
  obtain ⟨v,hv,ev⟩ := truncatePair x hx f F
  have bound j : ‖x j‖ ≤ 2 := by
    have tr := norm_add_le (x j - z j) (z j)
    rw [sub_add_cancel, unit] at tr
    have small : 1/(2:ℝ)^(n j+3) ≤ 1 :=
      (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
    linarith [show ‖x j - z j‖ ≤ _ from err j]
  have fits j : ‖toC (content (v j))‖ < (2:ℝ)^(w j) := by
    have tr := norm_add_le (toC (content (v j)) - x j * 2^f j) (x j * 2^f j)
    rw [sub_add_cancel, norm_mul, norm_pow, show ‖(2:ℂ)‖ = (2:ℝ) by norm_num] at tr
    have hw : f j + 3 ≤ w j := by dsimp [f,w,fractionBits,componentBits]; omega
    have pw := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hw
    rw [pow_add] at pw
    norm_num at pw
    nlinarith [mul_le_mul_of_nonneg_right (bound j) (by positivity : 0 ≤ (2:ℝ)^f j),
      ev j, show 1 ≤ (2:ℝ)^f j from one_le_pow₀ (by norm_num)]
  have short' j := Grid.short _ (Grid.into _) (fits j)
  let out (j : J) := wrapMap (w j) (content (v j))
  have focus' j : focus (w j + 1) (content (v j)) := by
    have le : (2:ℤ)^w j ≤ 2^(w j+1) := pow_le_pow_right₀ (by norm_num) (by omega)
    exact ⟨(short' j).1.trans_le le,(short' j).2.trans_le le⟩
  have encode j : mark (out j) = spell (fit (tally (w j+1),v j)) := by
    rw [spellG _ (fit_r ..),fit_small _ _ (focus' j)]
  refine ⟨out, ?_, fun j ↦ ?_⟩
  · simp_rw [encode]
    exact ((Regime.Has.pair (W.plus (.fix 1)) hv).ez (fit_easy.compose spell_easy))
  have eval : FixedPoint.value (g j) (out j) = toC (content (v j)) / (2:ℂ)^f j := by
    unfold FixedPoint.value meaning out
    rw [recovers _ (short' j)]
  have delta : ‖FixedPoint.value (g j) (out j)-x j‖ ≤ (3/2)/(2:ℝ)^f j := by
    rw [eval, show toC (content (v j))/(2:ℂ)^f j - x j =
      (toC (content (v j))-x j*2^f j)/(2:ℂ)^f j by
      rw [sub_div, mul_div_cancel_right₀ _ (by norm_num)]]
    rw [norm_div, norm_pow, show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
    exact div_le_div_of_nonneg_right (ev j) (by positivity)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (x j) _).trans
    ((add_le_add delta (err j)).trans ?_)
  change 3/2/((2:ℝ)^(n j+1)) + 1/2^(n j+3) ≤ 1/2^n j
  rw [pow_succ, pow_add]
  have hpos : 0 < (2:ℝ)^n j := by positivity
  field_simp
  linarith

attribute [local irreducible] componentBits fractionBits guardedK Prepared

/-- A complete local coefficient table in the physical order and exact record
layout taken by the guarded global tensor-prefix multiplication. -/
theorem Prepared.guardedRow {k n : J → ℕ} (K : Realizes s k) (N : Realizes s n)
    (z : (j : J) → Fin (n j) → ℂ) (unit : ∀ j i, ‖z j i‖ = 1)
    (hs : Prepared (_root_.OAI.Computability.IntegerMultiplication.Staff.signal n N) (fun t : Across n ↦ 70*guardedK (k t.1)+3)
      (fun t ↦ z t.1 t.2)) :
    ∃ v : (j : J) → Fin (n j) → Record (guardedK (k j)),
      s.Has (fun j ↦ List.ofFn fun i ↦ mark (k := componentBits (guardedK (k j))) (v j i)) ∧
      ∀ j i, ‖FixedPoint.value (guardedK (k j)) (v j i) - z j i‖ ≤ 1/(2:ℝ)^(70*guardedK (k j)) := by
  have G : Realizes s (fun j ↦ guardedK (k j)) := by
    unfold guardedK
    exact ((Realizes.fix 2).times K).plus (.fix 1)
  obtain ⟨v, h, err⟩ := Prepared.toRecord (s := _root_.OAI.Computability.IntegerMultiplication.Staff.signal n N)
    (g := fun t : Across n ↦ guardedK (k t.1)) (z := fun t ↦ z t.1 t.2)
    (landing n N _ G) (fun t ↦ unit t.1 t.2) hs
  exact ⟨fun j i ↦ v ⟨j,i⟩, harvest n N (fun j i ↦ mark (k := componentBits (guardedK (k j))) (v ⟨j,i⟩)) h,
    fun j i ↦ err ⟨j,i⟩⟩

end PhaseTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionPreparedPacket
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Preparing every local phase row and both unary rulers for a synchronized pass -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhaseTable

open IntegerMultiplication Code Strip Staff Dusk FixedPoint PhaseStream

attribute [local irreducible] componentBits fractionBits guardedK Prepared

/-- The setup language enumerates every row of a phase slot on its polynomial
local domains, then puts the rows in decreasing place value. The returned tree
is the input format read directly by the physical prefix generator's adapter. -/
theorem prepareGuardedPacket {J : Type} {s : Regime J} {d k : J → ℕ}
    (D : Realizes s d) (K : Realizes s k) (n : Across d → ℕ) (N : Realizes (signal d D) n)
    (phase : (t : Across d) → Fin (n t) → ℂ) (unit : ∀ t i, ‖phase t i‖ = 1)
    (h : Prepared (signal n N) (fun i : Across n ↦ 70*guardedK (k i.1.1)+3)
      (fun i ↦ phase i.1 i.2)) :
    ∃ v : (j : J) → (i : Fin (d j)) → Fin (n ⟨j,i⟩) → Record (guardedK (k j)),
      s.Small (fun j ↦ phaseTablePacket (guardedK (k j)) (radixRows (v j))) ∧
      ∀ (j : J) (i : Fin (d j)) (x : Fin (n ⟨j,i⟩)),
        ‖FixedPoint.value (guardedK (k j)) (v j i x) - phase ⟨j,i⟩ x‖
          ≤ 1/(2:ℝ)^(70*guardedK (k j)) := by
  have K' := landing d D _ K
  obtain ⟨v, hv, err⟩ := Prepared.guardedRow (k := fun t : Across d ↦ k t.1) K' N phase unit h
  let v' (j : J) (i : Fin (d j)) := v ⟨j,i⟩
  have packed := harvest d D (fun j i ↦ List.ofFn fun x ↦
    mark (k := componentBits (guardedK (k j))) (v' j i x)) hv
  have G : Realizes s (fun j ↦ guardedK (k j)) := by
    unfold guardedK
    exact ((Realizes.fix 2).times K).plus (.fix 1)
  have F : Realizes s (fun j ↦ fractionBits (guardedK (k j))) := by
    unfold fractionBits
    exact ((Realizes.fix 70).times G).plus (.fix 1)
  have W : Realizes s (fun j ↦ componentBits (guardedK (k j))+1) := by
    unfold componentBits
    exact (((Realizes.fix 96).times G).plus (.fix 4)).plus (.fix 1)
  refine ⟨v', ?_, fun j i x ↦ err ⟨j,i⟩ x⟩
  have ready := (Regime.Has.pair F W).pair (packed.ez Easy.reverse)
  change s.Has (fun j ↦ rawPhasePacket (w := componentBits (guardedK (k j))) (fractionBits (guardedK (k j)))
    (radixRows (d := d j) (r := fun i ↦ n ⟨j,i⟩) (v' j)))
  simpa only [rawPhasePacket, radixRows, List.map_reverse, List.map_ofFn, Function.comp_def,
    Realizes, box] using ready

end PhaseTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionGridPreparedPass
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.FixedPoint.coefficientWords_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.cast_massNat _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.ceil_mass _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherProgram.lift_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The synchronized phase layer from an ordinary setup header

The preparation program enumerates and rounds each small local block table.
The array pass reads the resulting raw nested records and applies their tensor
in physical order. A single additional polynomial in the descriptor scale
covers preparing the local entries, including all required copies.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace FixedPoint

open IntegerMultiplication Code Strip Staff PhaseStream PhaseTable BoxFin SynchronizedBlocks ShortFourier

private theorem mappedLabelRows {β : Type*} {d : ℕ} {r : Fin d → ℕ}
    (v : (j : Fin d) → Fin (r j) → β) (z : β) :
    (List.range d).map (fun t => (radixTable (labels r) t).map (lookupDefault v z)) = radixRows v := by
  rw [show (fun t => (radixTable (labels r) t).map (lookupDefault v z)) =
    (List.map (lookupDefault v z)) ∘ radixTable (labels r) from rfl,
    ← List.map_map,radixTable_range]
  simp [radixRows,List.map_reverse,List.map_ofFn,Function.comp_def,labels]

/-- The adapter, prefix sweep, and multiplication are one bounded program
on the raw numerical tables. On entry the array is parked next to the raw
table payload. On return it contains the specified block-diagonal result. -/
theorem rawSynchronizedPhasePass {I : Type} (k l : I → ℕ) (b : I → List (ℕ × ℕ))
    (hb : ∀ i, BoxShape.Valid (k i) (l i) (b i)) (hd : ∀ i, 4 ≤ (b i).length)
    (phase : ∀ i j, BlockAddress (BoxAxis (b i)) j → ℂ) (unit : ∀ i j a, ‖phase i j a‖ = 1)
    (v : ∀ i j, Fin (blockRadix (b i) j) → Record (guardedK (k i)))
    (err : ∀ i j t, ‖value _ (v i j t) - phaseAtBlockRank (hb i) (phase i) j t‖ ≤
      1/(2:ℝ)^(70*guardedK (k i)))
    (x : (i : I) → Fin (2^k i) → Record (k i)) (hk : ∀ i, 1 ≤ k i)
    (hx : ∀ i, ‖recordArray (x i)‖ ≤ (2 : ℝ)^(13*k i)) :
    ∃ (out : (i : I) → Fin (2^k i) → Record (k i))
      (hu : ∀ i z, ‖blockCoefficient (hb i) (hd i) (phase i) z‖ = 1),
      Space.BoundedTask (fun i => (2^k i+1)*GridTask.recordCost (k i))
        (fun i => (2^k i+1)*(k i+1))
        (fun i => .fork (send (List.ofFn fun z => Dusk.mark (x i z)))
          (phaseTablePacket (guardedK (k i)) (radixRows (v i))))
        (fun i => send (List.ofFn fun z => Dusk.mark (out i z))) ∧
      ∀ i, ‖recordArray (out i) -
        phaseLayerIsometry (blockCoefficient (hb i) (hd i) (phase i)) (hu i) (recordArray (x i))‖ ≤
          1 / (2 : ℝ)^(50*k i) := by
  let d i := (b i).length/4
  let keys i := labels (blockRadix (b i))
  let store i := lookupDefault (v i) (digitRecord _ 1)
  let ideal i := lookupDefault (phaseAtBlockRank (hb i) (phase i)) 1
  let data i := send (List.ofFn fun z => Dusk.mark (x i z))
  have localMatch (i) : blockLabelsMatch (hb i) (keys i) (ideal i) (phase i) := by
    intro j a
    simp [ideal,keys,labels,phaseAtBlockRank]
  obtain ⟨out,hu,applyTable,accurate⟩ := synchronizedPhasePass k l b hb hd keys ideal phase localMatch store
    (fun i j t => by simp [ideal,keys,labels,phaseAtBlockRank,unit])
    (fun i j t => by simpa [ideal,keys,labels,store] using err i j t) x hk hx
  let row i t := (radixTable (keys i) t).map (store i)
  have rows (i) : (List.range (d i)).map (row i) = radixRows (v i) := mappedLabelRows ..
  have count (i) : ((List.range (d i)).map (fun t => (row i t).length)).prod = 2^k i := by
    simp only [row,List.length_map]
    exact (radixTable_count _).trans (prod_blockRadix (hb i) (hd i))
  have prep := phaseTableInput_indexed k d row (fun i j hj => by
    obtain ⟨a,e⟩ := radixTable_row (keys i) hj
    simpa [row,e] using (blockRadix_bounds (hb i) a).1)
  simp_rw [rows] at prep
  have physical := (prep.right data).compose applyTable
  refine ⟨out,hu,physical.bound 1000 1000 ?_ ?_,accurate⟩
  · intro i
    have hw := ProductPass.streamSize (fun j => Dusk.mark (x i j)) (fun j => (record_size _ _).le)
    change (data i).count ≤ _ at hw
    have hh := Nat.mul_le_mul_left (2^k i) (GridTask.width_le_recordCost (k i))
    change (data i).count + _ + _ + 1 ≤ _
    rw [count i]
    nlinarith only [hw,hh,GridTask.width_le_recordCost (k i),Nat.zero_le (GridTask.recordCost (k i)),Nat.zero_le (2^k i)]
  · intro i
    have hw := ProductPass.streamSize (fun j => Dusk.mark (x i j)) (fun j => (record_size _ _).le)
    change (data i).count ≤ _ at hw
    simp only [count]
    apply Nat.succ_le_of_lt
    rw [max_lt_iff]
    constructor <;> nlinarith only [hw,Nat.zero_le (k i),Nat.zero_le (2^k i)]

/-- Prepare a small payload, preserve the original header, and run one array
pass. The setup clock is a polynomial in the descriptor scale and accounts
for transferring the payload and the header between the finite registers. -/
theorem passPreparedHeader {I : Type} {s : Regime I} {time space : I → ℕ}
    {packet data output : I → Tree} (ready : s.Small packet)
    (consume : Space.BoundedTask time space (fun i => .fork (data i) (packet i)) output) :
    ∃ setup : I → ℕ, Dom s.scale setup ∧
      Space.BoundedTask (fun i => setup i + (data i).count + time i)
        (fun i => setup i + (data i).count + space i)
        (fun i => .fork (s.header i) (data i)) (fun i => .fork (s.header i) (output i)) := by
  have volume := ready.extent
  obtain ⟨t,bound,build⟩ := ready
  let query i := Tree.fork (s.header i) (data i)
  let setup i := (s.header i).count + (packet i).count + t i
  have copied := Space.BoundedTask.of_time (Task.copy query)
  have keep := (Space.BoundedTask.of_time (Task.dropRight s.header data)).left query
  have compute := (Space.BoundedTask.of_time build).left data
  have switch := Space.BoundedTask.swap packet data
  have process := ((compute.compose switch).compose consume).right s.header
  have run := (copied.compose keep).compose process
  refine ⟨setup,(s.gauge.add volume).add bound,run.bound 50 50 ?_ ?_⟩
  · intro i
    dsimp [query,setup,Tree.count]
    omega
  · intro i
    dsimp [query,setup,Tree.count]
    omega

/-- A single fixed framed program prepares the block tables from its actual
descriptor, applies the synchronized tensor phase, and preserves the
descriptor for the subsequent array passes. -/
theorem preparedSynchronizedPhasePass_q684_oai {I : Type} (s : Regime I) (k l : I → ℕ)
    (b : I → List (ℕ × ℕ)) (hb : ∀ i, BoxShape.Valid (k i) (l i) (b i)) (hd : ∀ i, 4 ≤ (b i).length)
    (phase : ∀ i j, BlockAddress (BoxAxis (b i)) j → ℂ) (unit : ∀ i j a, ‖phase i j a‖ = 1)
    (K : Realizes s k) (D : Realizes s (fun i => (b i).length/4))
    (N : Realizes (signal _ D) (fun i : Across (fun t => (b t).length/4) => blockRadix (b i.1) i.2))
    (prepared : Prepared (signal _ N) (fun t => 70 * guardedK (k t.1.1) + 3)
      (fun t => phaseAtBlockRank (hb t.1.1) (phase t.1.1) t.1.2 t.2))
    (x : (i : I) → Fin (2^k i) → Record (k i)) (hk : ∀ i, 1 ≤ k i)
    (hx : ∀ i, ‖recordArray (x i)‖ ≤ (2 : ℝ)^(13*k i)) :
    ∃ (setup : I → ℕ) (out : (i : I) → Fin (2^k i) → Record (k i))
      (hu : ∀ i z, ‖blockCoefficient (hb i) (hd i) (phase i) z‖ = 1),
      Dom s.scale setup ∧
      Space.BoundedTask (fun i => setup i + (2^k i+1)*GridTask.recordCost (k i))
        (fun i => setup i + (2^k i+1)*(k i+1))
        (fun i => .fork (s.header i) (send (List.ofFn fun z => Dusk.mark (x i z))))
        (fun i => .fork (s.header i) (send (List.ofFn fun z => Dusk.mark (out i z)))) ∧
      ∀ i, ‖recordArray (out i) -
        phaseLayerIsometry (blockCoefficient (hb i) (hd i) (phase i)) (hu i) (recordArray (x i))‖ ≤
          1 / (2 : ℝ)^(50*k i) := by
  obtain ⟨v,build,err⟩ := prepareGuardedPacket D K _ N
    (fun i t => phaseAtBlockRank (hb i.1) (phase i.1) i.2 t) (fun i t => unit i.1 i.2 _) prepared
  obtain ⟨out,hu,pass,accurate⟩ := rawSynchronizedPhasePass k l b hb hd phase unit v err x hk hx
  obtain ⟨setup,clock,complete⟩ := passPreparedHeader build pass
  refine ⟨setup,out,hu,clock,complete.bound 500 500 ?_ ?_,accurate⟩
  · intro i
    have hw := ProductPass.streamSize (fun j => Dusk.mark (x i j)) (fun j => (record_size _ _).le)
    have hwc := GridTask.width_le_recordCost (k i)
    have hm := Nat.mul_le_mul_left (2^k i) hwc
    change size (List.ofFn _) ≤ _ at hw
    change setup i + size (List.ofFn _) + _ + 1 ≤ _
    nlinarith only [hw,hwc,hm,Nat.zero_le (setup i),Nat.zero_le (2^k i)]
  · intro i
    have hw := ProductPass.streamSize (fun j => Dusk.mark (x i j)) (fun j => (record_size _ _).le)
    change size (List.ofFn _) ≤ _ at hw
    change setup i + size (List.ofFn _) + _ + 1 ≤ _
    nlinarith only [hw,Nat.zero_le (setup i),Nat.zero_le (2^k i),Nat.zero_le (k i)]

end FixedPoint

end

end NearSquareRoot
end Computability
end OAI
end

theorem solution : type_of% @OAI.Computability.NearSquareRoot.FixedPoint.preparedSynchronizedPhasePass_q684_oai := @OAI.Computability.NearSquareRoot.FixedPoint.preparedSynchronizedPhasePass_q684_oai
