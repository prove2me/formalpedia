-- Prove2me | Theorems.hex_42.hex_27.Thm_AdaptiveRefresh_Main_Reduction_scheduler_root_delivery_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_root_delivery_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-16T17:49:52.037845+00:00
-- url     : https://prove2.me/theorems/4227cb8b-5a80-53cc-9102-f56b72d9e929
-- title:
--   The installed scheduler delivers the public update to its parked root
-- statement:
--   Delivery reestablishes the root context and log, preserves unrelated storage, and resumes at the saved source address.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_4c.hex_50.Def_AdaptiveRefresh_Main_Reduction_SchedulerRootDelivery

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem scheduler_root_delivery_specifications :
  (∀ (P pre post : OnlineProgram)
    (resume target n m T : ℕ) (regs : List (Bool × ℕ)) (ε φ : ℝ)
    (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState) (child : ArithmeticState)
    (layout : P = pre ++ schedulerPublishCode pre.length resume regs ++ post)
    (pc : s.machine.pc = pre.length+1) (live : s.machine.halted = false) (running : s.done = false)
    (add : Bool) (id u v : ℕ) (message : s.message = forwardedMessage add id u v 1)
    (stored : StoredChild regs (atContext s.machine 1) child)
    (supported : RegistersSupported regs (activeChildState s.machine 0)) (buffers : ArithmeticState)
    {old : EncodedUpdate} (input : ChildInputArrays buffers n m φ G old)
    (metadata : ∀ j : Fin 9, s.machine.nm (metadataHead (atContext s.machine 1)+j.val) =
      buffers.nr (childMetadataRegisters[j.val]'j.isLt))
    (saved : buffers.nr 54 = target) (floor : buffers.nr 56 = s.machine.nr 56)
    (nat : buffers.nm = s.machine.nm) (real : buffers.rm = s.machine.rm)
    (separateN : buffers.nr 17+buffers.nr 21 ≤ buffers.nr 19)
    (separateR : buffers.nr 18+buffers.nr 22 ≤ buffers.nr 20)
    (roomN : buffers.nr 19+4 ≤ buffers.nr 56) (roomR : buffers.nr 20+1 ≤ buffers.nr 56)
    (fits : 1 < 2^s.machine.nr 2)
    (logBase : s.machine.nr 38 = ledgerLogAddress (s.machine.nr 2) (s.machine.nr 56) 0)
    (logStride : s.machine.nr 41 = 8*2^s.machine.nr 2),
    let ticks := 3+((if add then 41 else 24)+
      (24+regs.length*(4*s.machine.nr 2+11)+((if add then 7 else 3)+1)))
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.halted = false ∧
    t.machine.pc = resume ∧ activeChildState t.machine child.pc = child ∧
    ChildInputArrays t.machine n m φ G t.message ∧ ChildLogConfigured t.machine ∧
    t.machine.nr 1 = 1 ∧ t.machine.nr 1 < 2^t.machine.nr 2 ∧
    (∀ j, j ∈ ([2,38,41,56,57,58,59,61,63] : List ℕ) → t.machine.nr j = s.machine.nr j) ∧
    (∀ i, i < buffers.nr 19 ∨ buffers.nr 19+4 ≤ i → t.machine.nm i = s.machine.nm i) ∧
    (∀ i ≠ buffers.nr 20, t.machine.rm i = s.machine.rm i) ∧
    (∀ j, 17 ≤ j → j ≤ 22 → t.machine.nr j = buffers.nr j) ∧
    t.machine.nr 54 = target ∧ t.machine.rr 62 = s.machine.rr 62) ∧
  (∀ (P pre post resumePre resumePost : OnlineProgram)
    (before after : List ℕ) (target n m T : ℕ) (regs : List (Bool × ℕ)) (ε φ : ℝ)
    (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState) (child : ArithmeticState)
    (layout : P = pre ++ schedulerPublishCode pre.length resumePre.length regs ++ post)
    (resumeLayout : P = resumePre ++ (resumeDispatchCode resumePre.length (before++target::after)).map .core ++ resumePost)
    (smaller : ∀ address ∈ before, address < target)
    (pc : s.machine.pc = pre.length+1) (live : s.machine.halted = false) (running : s.done = false)
    (add : Bool) (id u v : ℕ) (message : s.message = forwardedMessage add id u v 1)
    (stored : StoredChild regs (atContext s.machine 1) child)
    (supported : RegistersSupported regs (activeChildState s.machine 0)) (buffers : ArithmeticState)
    {old : EncodedUpdate} (input : ChildInputArrays buffers n m φ G old)
    (metadata : ∀ j : Fin 9, s.machine.nm (metadataHead (atContext s.machine 1)+j.val) =
      buffers.nr (childMetadataRegisters[j.val]'j.isLt))
    (saved : buffers.nr 54 = target) (floor : buffers.nr 56 = s.machine.nr 56)
    (nat : buffers.nm = s.machine.nm) (real : buffers.rm = s.machine.rm)
    (separateN : buffers.nr 17+buffers.nr 21 ≤ buffers.nr 19)
    (separateR : buffers.nr 18+buffers.nr 22 ≤ buffers.nr 20)
    (roomN : buffers.nr 19+4 ≤ buffers.nr 56) (roomR : buffers.nr 20+1 ≤ buffers.nr 56)
    (fits : 1 < 2^s.machine.nr 2)
    (logBase : s.machine.nr 38 = ledgerLogAddress (s.machine.nr 2) (s.machine.nr 56) 0)
    (logStride : s.machine.nr 41 = 8*2^s.machine.nr 2),
    let ticks := (2*before.length+3)+(3+((if add then 41 else 24)+
      (24+regs.length*(4*s.machine.nr 2+11)+((if add then 7 else 3)+1))))
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.halted = false ∧
    t.machine.pc = target ∧ activeChildState t.machine child.pc = child ∧
    ChildInputArrays t.machine n m φ G t.message ∧ ChildLogConfigured t.machine ∧
    t.machine.nr 1 = 1 ∧ t.machine.nr 1 < 2^t.machine.nr 2 ∧
    (∀ j, j ∈ ([2,38,41,56,57,58,59,61,63] : List ℕ) → t.machine.nr j = s.machine.nr j) ∧
    (∀ i, i < buffers.nr 19 ∨ buffers.nr 19+4 ≤ i → t.machine.nm i = s.machine.nm i) ∧
    (∀ i ≠ buffers.nr 20, t.machine.rm i = s.machine.rm i) ∧
    (∀ j, 17 ≤ j → j ≤ 22 → t.machine.nr j = buffers.nr j) ∧
    let deliverTicks := 3+((if add then 41 else 24)+
      (24+regs.length*(4*s.machine.nr 2+11)+((if add then 7 else 3)+1)))
    let delivery := (onlineStep P n m 0 T ε G false S ω)^[deliverTicks] s
    delivery.machine.pc = resumePre.length ∧ delivery.done = false ∧ delivery.machine.halted = false ∧
      delivery.machine.nr 1 = 1 ∧ delivery.history.2.2 = s.history.2.2 ∧
      ChildInputArrays delivery.machine n m φ G s.message ∧ delivery.machine.nr 54 = target ∧
      t.machine.rr 62 = s.machine.rr 62) := by sorry

end AdaptiveRefresh.Main.Reduction
