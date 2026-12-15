-- Prove2me | Theorems.hex_06.hex_80.Thm_AdaptiveRefresh_Main_Reduction_child_memory_specifications
-- name    : AdaptiveRefresh.Main.Reduction.child_memory_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-15T21:12:50.595387+00:00
-- url     : https://prove2.me/theorems/06805ad5-6e25-5076-b253-5ebf4cff3abc
-- title:
--   Correctness and memory framing of translated child loads and stores
-- statement:
--   The translated load or store simulates the requested operation in the active child. The coordinator's control registers and reserved memory remain valid, other contexts retain their data, and an embedded instruction preserves the outer strategy's observations.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_75.hex_ab.Def_AdaptiveRefresh_Main_Reduction_ChildMemory

set_option autoImplicit false
open VehicleRoutingSurvey.Routing

open private registerLoadTail from Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters
open private shiftPC from Definitions.hex_ef.hex_9f.Def_AdaptiveRefresh_Main_Reduction_InstructionBlocks
open private contextAccess from Definitions.hex_da.hex_64.Def_AdaptiveRefresh_Main_Reduction_SchedulerMemory
open private writtenRegister from Definitions.hex_d9.hex_1d.Def_AdaptiveRefresh_Main_Reduction_ChildCompiler

namespace AdaptiveRefresh.Main.Reduction

theorem child_memory_specifications :
  (∀ (pre post : OnlineProgram) (block : List ArithmeticInstruction)
    (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ)
    (s : InteractionState) (ticks : ℕ) (pc : s.machine.pc = pre.length) (running : s.done = false)
    (live : ((arithmeticStep block)^[ticks] {s.machine with pc := 0}).halted = false)
    (i : ℕ) (inside : i < ticks),
    let q := (onlineStep (embedCoreBlock pre block post) n m b T ε G dec S ω)^[i] s
    pre.length ≤ q.machine.pc ∧ q.machine.pc < pre.length+block.length) ∧
  (∀ (bank store : Bool) (address value : ℕ) (s : ArithmeticState)
    (pc : s.pc = 0) (live : s.halted = false),
    let dst := childReg value
    let addr := contextAddress (s.nr 2) (s.nr 1) (s.nr 56+childDataCell (s.nr (childReg address)))
    let t := (arithmeticStep (childContextMemoryCode bank store address value))^[4*s.nr 2+13] s
    t.pc = (childContextMemoryCode bank store address value).length ∧ t.halted = false ∧
    t.nm = (if !bank && store then Function.update s.nm addr (s.nr dst) else s.nm) ∧
    t.rm = (if bank && store then Function.update s.rm addr (s.rr dst) else s.rm) ∧
    (store = false → if bank then t.rr dst = s.rm addr else t.nr dst = s.nm addr)) ∧
  (∀ (bank store field : Bool) (address value reg ticks : ℕ)
    (s : ArithmeticState) (safe : reg = 1 ∨ reg = 2 ∨ 8 ≤ reg)
    (dest : field = bank → store = false → reg ≠ childReg value),
    let t := (arithmeticStep (childContextMemoryCode bank store address value))^[ticks] s
    if field then t.rr reg = s.rr reg else t.nr reg = s.nr reg) ∧
  (∀ (s : ArithmeticState) (live : s.halted = false)
    (registers : ∀ j, 64 ≤ j → s.nr j = 0 ∧ s.rr j = 0)
    (memory : ∀ i, s.nr 56 ≤ i → s.nm i = 0 ∧ s.rm i = 0),
    activeChildState s 0 = ({} : ArithmeticState)) ∧
  (∀ (bank store : Bool) (address value : ℕ)
    (s : ArithmeticState) (hp : s.pc = 0) (hl : s.halted = false)
    (hc : s.nr 1 < 2 ^ s.nr 2),
    let t := (arithmeticStep (childContextMemoryCode bank store address value))^[4*s.nr 2+13] s
    activeChildState t 1 = arithmeticStep [childMemoryOp bank store address value] (activeChildState s 0)) ∧
  (∀ {s t : ArithmeticState} (f : ChildRunFrame s t)
    (ctx : ℕ) (small : ctx < 2^s.nr 2) (other : ctx ≠ s.nr 1) (live : 0 < ctx),
    contextBankView t.nm (s.nr 56) (s.nr 2) ctx = contextBankView s.nm (s.nr 56) (s.nr 2) ctx ∧
    contextBankView t.rm (s.nr 56) (s.nr 2) ctx = contextBankView s.rm (s.nr 56) (s.nr 2) ctx) ∧
  (∀ {s t u : ArithmeticState} (a : ChildRunFrame s t)
    (b : ChildRunFrame t u),
    ChildRunFrame s u) ∧
  (∀ {s t : ArithmeticState}
    (ctrl : ∀ j, (j = 1 ∨ j = 2 ∨ 17 ≤ j ∧ j ≤ 30 ∨ 37 ≤ j ∧ j ≤ 38 ∨ j = 40 ∨ j = 41 ∨ 56 ≤ j ∧ j < 64) →
      t.nr j = s.nr j)
    (nat : t.nm = s.nm) (real : t.rm = s.rm),
    ChildRunFrame s t) ∧
  (∀ (leading trailing : OnlineProgram) (bank store : Bool)
    (address value n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy)
    (ω : ℕ → ℝ) (s : InteractionState) (hp : s.machine.pc = leading.length)
    (hd : s.done = false) (hl : s.machine.halted = false)
    (hc : s.machine.nr 1 < 2 ^ s.machine.nr 2),
    let block := childContextMemoryCode bank store address value
    let ticks := 4*s.machine.nr 2+13
    let t := (onlineStep (embedCoreBlock leading block trailing) n m b T ε G dec S ω)^[ticks] s
    t = {s with machine := t.machine, work := s.work+ticks} ∧
    t.machine.pc = leading.length + block.length ∧
    activeChildState t.machine 1 =
      arithmeticStep [childMemoryOp bank store address value] (activeChildState s.machine 0) ∧
    ChildRunFrame s.machine t.machine ∧ t.machine.nr 40 = s.machine.nr 40 ∧
    (∀ i < ticks, let q := (onlineStep (embedCoreBlock leading block trailing) n m b T ε G dec S ω)^[i] s
      leading.length ≤ q.machine.pc ∧ q.machine.pc < leading.length+block.length)) := by sorry

end AdaptiveRefresh.Main.Reduction
