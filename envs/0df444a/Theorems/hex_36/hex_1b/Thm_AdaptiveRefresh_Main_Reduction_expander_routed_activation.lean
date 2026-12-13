-- Prove2me | Theorems.hex_36.hex_1b.Thm_AdaptiveRefresh_Main_Reduction_expander_routed_activation
-- name    : AdaptiveRefresh.Main.Reduction.expander_routed_activation
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-13T00:30:22.322253+00:00
-- url     : https://prove2.me/theorems/361b8faf-d652-56bb-9062-29e1abe3a4d6
-- title:
--   Route an expander phase activation to the active child
-- statement:
--   The scheduler routes the activation into the active child state with the expected context.
-- source:
--   https://arxiv.org/pdf/2612.15095#page=7

import Definitions.hex_8f.hex_da.Def_AdaptiveRefresh_Main_ExpanderLoopState
set_option autoImplicit false

open MeasureTheory Filter VehicleRoutingSurvey.Routing
open scoped ENNReal BigOperators Topology

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

theorem AdaptiveRefresh.Main.Reduction.expander_routed_activation (slots : ℕ) (leading trailing child : OnlineProgram)
    (coord n m T cn cm cT : ℕ) (ε η : ℝ) (G childG : Graph) (dec childDec : Bool)
    (S childS : Strategy) (s ch : InteractionState) (tapes : Fin (slots+1) → BucketTape)
    (childTape : BucketTape)
    (pc : s.machine.pc = schedulerChildEntry leading.length child ch.machine.pc)
    (machine : ch.machine = activeChildState s.machine ch.machine.pc)
    (inputs : ChildInputArrays s.machine cn cm η childG ch.message)
    (fits : s.machine.nr 1 < 2^s.machine.nr 2) (log : ChildLogConfigured s.machine)
    (running : s.done = false)
    (tape : tapes (schedulerActiveSlot slots s) = fun i => childTape (ch.history.2.2.length+i))
    (more : ∃ i, ch.outputs.length <
      ((onlineStep child cn cm 0 cT η childG childDec childS childTape)^[i] ch).outputs.length) :
    ∃ k ticks, ticks ≤ k*(4*s.machine.nr 2+18)+2 ∧ ∃ stores,
      let v := (onlineStep child cn cm 0 cT η childG childDec childS childTape)^[k] ch
      let paused := pausedYield child cn cm 0 cT η childG childDec childTape v
      let P := compiledSchedulerChild leading coord child trailing
      let advance u x := onlineStep P n m 0 T ε G dec S (fun _ => x) u
      let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
        (fun u => popActivationTape (schedulerActiveSlot slots u))
      let t := ((routed^[ticks]) (s,tapes)).1
      t.machine.pc = coord ∧ t.machine.nr 54 = schedulerChildEntry leading.length child (v.machine.pc+1) ∧
      t.work = s.work+ticks ∧ t.outputs = s.outputs ∧ t.G = s.G ∧ t.message = s.message ∧
      t.history.1 = s.history.1 ∧ t.history.2.1 = s.history.2.1 ∧
      paused.outputs = ch.outputs ++ [⟨v.G,readOutput (activeChildState t.machine v.machine.pc),v.work+1⟩] ∧
      activeChildState t.machine (v.machine.pc+1) = paused.machine ∧ ChildRunFrame s.machine t.machine ∧
      ChildLogSegment s.machine t.machine stores ∧ ChildStoreTrace ch.machine stores v.machine ∧ stores.length ≤ k ∧
      v.done = false ∧ v.machine.halted = false ∧ child[v.machine.pc]? = some .yield ∧
      v.outputs = ch.outputs ∧ v.work = ch.work+k ∧
      t.done = false ∧ t.machine.halted = false ∧
      ((routed^[ticks]) (s,tapes)).2 =
        Function.update tapes (schedulerActiveSlot slots s) (fun i => childTape (v.history.2.2.length+i)) ∧
      t.history.2.2.length + ch.history.2.2.length = s.history.2.2.length + v.history.2.2.length ∧
      ∀ i < ticks, let u := ((routed^[i]) (s, tapes)).1
        u ∈ schedulerDrawStates P → schedulerActiveSlot slots u = schedulerActiveSlot slots s := by sorry
