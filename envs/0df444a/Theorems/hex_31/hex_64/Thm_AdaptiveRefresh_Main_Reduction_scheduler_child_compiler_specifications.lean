-- Prove2me | Theorems.hex_31.hex_64.Thm_AdaptiveRefresh_Main_Reduction_scheduler_child_compiler_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_child_compiler_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-15T23:07:12.795683+00:00
-- url     : https://prove2.me/theorems/3164a03e-0fac-56da-911e-df08d0c8b92b
-- title:
--   Layout and execution of compiled expander-scheduler children
-- statement:
--   The compiled children and coordinator occupy the specified program ranges. Their return addresses appear in the dispatch table, and child memory operations, yields and draws execute with the stated state and work effects.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_40.hex_8b.Def_AdaptiveRefresh_Main_Reduction_SchedulerCompiler

set_option autoImplicit false
open VehicleRoutingSurvey.Routing

open private plainHooks contextAccessBlock width blocks from Definitions.hex_40.hex_8b.Def_AdaptiveRefresh_Main_Reduction_SchedulerCompiler

namespace AdaptiveRefresh.Main.Reduction

theorem scheduler_child_compiler_specifications :
  (∀ (start : ℕ) (P : OnlineProgram),
    Monotone (schedulerChildEntry start P)) ∧
  (∀ (leading : OnlineProgram) (coord : ℕ)
    (P suffix : OnlineProgram) {pc : ℕ} (outside : P.length ≤ pc),
    (compiledSchedulerChild leading coord P suffix)[schedulerChildEntry leading.length P pc]? =
      some (.core .halt)) ∧
  (∀ (leading trailing before after : OnlineProgram)
    (coord : ℕ) (op : OnlineInstruction),
    let P := before ++ op :: after
    let entry := schedulerChildEntry leading.length P
    ∃ left right : OnlineProgram, left.length = entry before.length ∧
      compiledSchedulerChild leading coord P trailing =
        left ++ schedulerChildOp entry coord before.length op ++ right) ∧
  (∀ (leading trailing before after : OnlineProgram)
    (coord address value : ℕ) (bank store : Bool) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState),
    let op := childMemoryOp bank store address value
    let P := before ++ OnlineInstruction.core op :: after
    let entry := schedulerChildEntry leading.length P
    s.machine.pc = entry before.length → s.done = false → s.machine.halted = false →
    s.machine.nr 1 < 2^s.machine.nr 2 → ChildLogConfigured s.machine →
    let ticks := schedulerMemoryTicks (s.machine.nr 2) store
    let t := (onlineStep (compiledSchedulerChild leading coord P trailing) n m b T ε G dec S ω)^[ticks] s
    t = {s with machine := t.machine, work := s.work+ticks} ∧
    t.machine.pc = entry (before.length+1) ∧
    activeChildState t.machine 1 = arithmeticStep [op] (activeChildState s.machine 0) ∧
      ChildRunFrame s.machine t.machine ∧
      ChildLogSegment s.machine t.machine (childStoreAt op (activeChildState s.machine 0)) ∧
      (∀ i < ticks, let q := (onlineStep (compiledSchedulerChild leading coord P trailing) n m b T ε G dec S ω)^[i] s
        entry before.length ≤ q.machine.pc ∧ q.machine.pc < entry (before.length+1))) ∧
  (∀ (leading trailing before after : OnlineProgram)
    (coord n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy)
    (ω : ℕ → ℝ) (s : InteractionState),
    let P := before ++ OnlineInstruction.yield :: after
    let entry := schedulerChildEntry leading.length P
    s.machine.pc = entry before.length → s.done = false → s.machine.halted = false →
    (onlineStep (compiledSchedulerChild leading coord P trailing) n m b T ε G dec S ω)^[2] s =
      {s with
        machine := {s.machine with pc := coord, nr := Function.update s.machine.nr 54 (entry (before.length+1))}
        work := s.work+2}) ∧
  (∀ (start : ℕ) (child : OnlineProgram) {pc coord : ℕ}
    {op : OnlineInstruction} (fetch : child[pc]? = some op),
    let entry := schedulerChildEntry start child
    entry (pc+1) = entry pc + (schedulerChildOp entry coord pc op).length) ∧
  (∀ (leading trailing child : OnlineProgram) (coord : ℕ)
    {pc : ℕ} {op : OnlineInstruction} (fetch : child[pc]? = some op),
    let entry := schedulerChildEntry leading.length child
    ∃ left right : OnlineProgram, left.length = entry pc ∧
      compiledSchedulerChild leading coord child trailing = left ++ schedulerChildOp entry coord pc op ++ right) ∧
  (∀ (leading trailing child : OnlineProgram) (coord : ℕ)
    {pc dst : ℕ} (fetch : child[pc]? = some (.uniform dst))
    (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy)
    (ω : ℕ → ℝ) (s : InteractionState) (hd : s.done = false) (hl : s.machine.halted = false)
    (hp : s.machine.pc = schedulerChildEntry leading.length child pc),
    let x := ω s.history.2.2.length
    onlineStep (compiledSchedulerChild leading coord child trailing) n m b T ε G dec S ω s =
      {s with
        machine := {s.machine with
          pc := schedulerChildEntry leading.length child (pc+1)
          rr := Function.update s.machine.rr (childReg dst) x}
        work := s.work+1
        history := (s.history.1,s.history.2.1,s.history.2.2 ++ [x])}) ∧
  (∀ (front decomposer child coordinator : OnlineProgram)
    (onDecomposition onChild : ℕ),
    front <+: schedulerProgram front decomposer child coordinator onDecomposition onChild) ∧
  (∀ (front decomp child coordinator : OnlineProgram)
    (onDecomposition onChild : ℕ),
    let childStart := front.length + schedulerBodyLength decomp
    let coordStart := childStart + schedulerBodyLength child
    ∃ suffix : OnlineProgram, schedulerProgram front decomp child coordinator onDecomposition onChild =
      compiledSchedulerChild front (coordStart+onDecomposition) decomp suffix) ∧
  (∀ (front decomp child coordinator : OnlineProgram)
    (onDecomposition onChild : ℕ),
    let childStart := front.length + schedulerBodyLength decomp
    let coordStart := childStart + schedulerBodyLength child
    ∃ leading : OnlineProgram, leading.length = childStart ∧
      schedulerProgram front decomp child coordinator onDecomposition onChild =
        compiledSchedulerChild leading (coordStart+onChild) child coordinator) ∧
  (∀ (front decomp child coordinator : OnlineProgram)
    (onDecomposition onChild j : ℕ),
    let start := front.length+schedulerBodyLength decomp+schedulerBodyLength child
    (schedulerProgram front decomp child coordinator onDecomposition onChild)[start+j]? = coordinator[j]?) ∧
  (∀ (front decomp child coordinator : OnlineProgram)
    (onDecomposition onChild : ℕ),
    ∃ pre : OnlineProgram, pre.length = front.length+schedulerBodyLength decomp+schedulerBodyLength child ∧
      schedulerProgram front decomp child coordinator onDecomposition onChild = pre++coordinator) ∧
  (∀ (front : ℕ) (decomp child : OnlineProgram)
    (slot : Bool) (pc : ℕ)
    (inside : pc ≤ (if slot then child else decomp).length),
    let start := if slot then front+schedulerBodyLength decomp else front
    let target := schedulerChildEntry start (if slot then child else decomp) pc
    ∃ pre post, schedulerReturnTargets front decomp child = pre ++ target :: post ∧
      ∀ j ∈ pre, j < target) ∧
  (∀ (front : ℕ) (decomp child : OnlineProgram)
    (address : ℕ) (inTable : address ∈ schedulerReturnTargets front decomp child),
    front ≤ address) := by sorry

end AdaptiveRefresh.Main.Reduction
