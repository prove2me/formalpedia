-- Prove2me | Theorems.hex_29.hex_87.Thm_AdaptiveRefresh_Main_Reduction_scheduler_root_update_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_root_update_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-17T00:29:36.634451+00:00
-- url     : https://prove2.me/theorems/29878541-88ee-5829-b789-d3d62403c21e
-- title:
--   The installed root executes the next source update and parks its report
-- statement:
--   The native root delivers its report to the scan while preserving the child ledger and the tape and work certificates.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_31.hex_f7.Def_AdaptiveRefresh_Main_Reduction_SchedulerRootUpdate

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem scheduler_root_update_specifications :
  (∀ (lead tail decomposer callbackPre callbackPost : OnlineProgram)
    (regs : List (Bool × ℕ)) (callback scan slots n m T : ℕ)
    (ε φ : ℝ) (G : Graph) (S rootStrategy : Strategy) (ω rootTape : BucketTape) (s ch : InteractionState)
    (tapes : Fin (slots+1) → BucketTape) (batches : List PieceBatch)
    (ledger : SchedulerLiveLedger regs batches s.machine)
    (layout : compiledSchedulerChild lead callback decomposer tail =
      callbackPre ++ schedulerDecompositionCallback callbackPre.length scan regs ++ callbackPost)
    (address : callbackPre.length = callback)
    (pc : s.machine.pc = schedulerChildEntry lead.length decomposer ch.machine.pc)
    (view : ch.machine = activeChildState s.machine ch.machine.pc)
    (inputs : ChildInputArrays s.machine n m φ G ch.message) (readyLog : ChildLogConfigured s.machine)
    (running : s.done = false) (root : s.machine.nr 1 = 1) (rootFits : 1 < 2^s.machine.nr 2)
    (current : ch.G = s.G)
    (stream : tapes (schedulerActiveSlot slots s) = fun i => rootTape (ch.history.2.2.length+i))
    (more : ∃ i, ch.outputs.length <
      ((onlineStep decomposer n m 0 T φ G false rootStrategy rootTape)^[i] ch).outputs.length)
    (decode : ∀ i, let v := (onlineStep decomposer n m 0 T φ G false rootStrategy rootTape)^[i] ch
      v.done = false → v.machine.halted = false → decomposer[v.machine.pc]? = some .yield → v.outputs = ch.outputs →
      ∃ edits, decodeEdits (readOutput v.machine).length (readOutput v.machine) = some edits)
    (supported : ∀ i, let v := (onlineStep decomposer n m 0 T φ G false rootStrategy rootTape)^[i] ch
      v.done = false → v.machine.halted = false → decomposer[v.machine.pc]? = some .yield → v.outputs = ch.outputs →
      RegistersSupported regs (pausedYield decomposer n m 0 T φ G false rootTape v).machine)
    (space : 3*s.machine.nm 0 < metadataHead s.machine) (rootMetadata : metadataHead s.machine+9 ≤ s.machine.nr 56)
    (childMetadata : ∀ b ∈ batches, metadataHead (atContext s.machine (ledger.slot b.start.key))+9 ≤ s.machine.nr 56)
    (emptyMarks : ∀ key, s.machine.nm (frameRemovalAddress (s.machine.nr 2) (s.machine.nr 56) key) = 0),
    let P := compiledSchedulerChild lead callback decomposer tail
    let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun q => popActivationTape (schedulerActiveSlot slots q))
    ∃ k ticks, ∃ edits,
      let before := (onlineStep decomposer n m 0 T φ G false rootStrategy rootTape)^[k] ch
      let paused := pausedYield decomposer n m 0 T φ G false rootTape before
      let frame := readOutput paused.machine
      let t := (routed^[ticks] (s,tapes)).1
      ticks ≤ k*(4*s.machine.nr 2+18)+2+(regs.length*(4*s.machine.nr 2+11)+24+(2*(4*s.machine.nr 2+6)+8)+3) ∧
      t.outputs = s.outputs ∧ t.G = s.G ∧ t.work = s.work+ticks ∧
      paused.outputs = ch.outputs ++ [⟨s.G,frame,before.work+1⟩] ∧
      StoredChild regs t.machine paused.machine ∧
      before.done = false ∧ before.machine.halted = false ∧ decomposer[before.machine.pc]? = some .yield ∧
      decodeEdits frame.length frame = some edits ∧
      (∃ ready : SchedulerPassInvariant regs scan paused.machine.pc (s.machine.nr 2) 1 (s.machine.nr 56) frame
        ⟨frameRecordCount edits,(fun _ => 0),batches⟩ edits t,
          ready.pieces.paused = ledger.paused ∧ ready.pieces.slot = ledger.slot) ∧
      (routed^[ticks] (s,tapes)).2 =
        Function.update tapes (schedulerActiveSlot slots s) (fun i => rootTape (before.history.2.2.length+i)) ∧
      (∀ j : Fin 9, t.machine.nm (metadataHead s.machine+j.val) =
        if j.val = 8 then schedulerChildEntry lead.length decomposer (before.machine.pc+1)
        else s.machine.nr (childMetadataRegisters[j.val]'j.isLt)) ∧
      (∀ i < s.machine.nr 56, i < metadataHead s.machine ∨ metadataHead s.machine+9 ≤ i →
        t.machine.nm i = s.machine.nm i ∧ t.machine.rm i = s.machine.rm i) ∧
      (∀ j, j ∈ ([38,41,57,58,59,63] : List ℕ) → t.machine.nr j = s.machine.nr j) ∧
      t.machine.nr 61 = 2*2^s.machine.nr 2 ∧
      (∀ ctx < 2^s.machine.nr 2, 2 ≤ ctx → ∀ i,
        contextBankView t.machine.nm (s.machine.nr 56) (s.machine.nr 2) ctx i =
          contextBankView s.machine.nm (s.machine.nr 56) (s.machine.nr 2) ctx i ∧
        contextBankView t.machine.rm (s.machine.nr 56) (s.machine.nr 2) ctx i =
          contextBankView s.machine.rm (s.machine.nr 56) (s.machine.nr 2) ctx i) ∧
      (∀ full seen, unreadActivationTapes full seen = tapes →
        let counter := routedReadStep (schedulerDrawStates P) (schedulerActiveSlot slots) advance full
        let slot := schedulerActiveSlot slots s
        counter^[ticks] (s,seen) = (t,Function.update seen slot
          (seen slot+(paused.history.2.2.length-ch.history.2.2.length)))) ∧
      Nonempty (SchedulerRootVisit (fun i => ((routed^[i]) (s,tapes)).1) 0 callback lead.length
        (schedulerChildEntry lead.length decomposer decomposer.length) 1 ticks regs paused.machine.pc) ∧
      t.machine.rr 62 = s.machine.rr 62) ∧
  (∀ (lead tail decomposer callbackPre callbackPost pre post resumePre resumePost : OnlineProgram)
    (regs : List (Bool × ℕ)) (before after : List ℕ) (callback scan slots n m T : ℕ)
    (ε φ : ℝ) (G : Graph) (S rootStrategy : Strategy) (ω rootTape : BucketTape) (s ch : InteractionState)
    (tapes : Fin (slots+1) → BucketTape) (batches : List PieceBatch)
    (ledger : SchedulerLiveLedger regs batches s.machine)
    (park : compiledSchedulerChild lead callback decomposer tail =
      callbackPre ++ schedulerDecompositionCallback callbackPre.length scan regs ++ callbackPost)
    (callbackAt : callbackPre.length = callback)
    (publish : compiledSchedulerChild lead callback decomposer tail = pre ++ schedulerPublishCode pre.length resumePre.length regs ++ post)
    (resume : compiledSchedulerChild lead callback decomposer tail = resumePre ++
      (resumeDispatchCode resumePre.length (before++schedulerChildEntry lead.length decomposer ch.machine.pc::after)).map .core ++ resumePost)
    (ordered : ∀ p ∈ before, p < schedulerChildEntry lead.length decomposer ch.machine.pc)
    (pc : s.machine.pc = pre.length+1) (live : s.machine.halted = false) (running : s.done = false)
    (add : Bool) (id u v : ℕ) (message : s.message = forwardedMessage add id u v 1)
    (childMessage : ch.message = s.message) (childGraph : ch.G = s.G)
    (stored : StoredChild regs (atContext s.machine 1) ch.machine)
    (supported : RegistersSupported regs (activeChildState s.machine 0)) (buffers : ArithmeticState)
    {old : EncodedUpdate} (input : ChildInputArrays buffers n m φ G old)
    (savedMetadata : ∀ j : Fin 9, s.machine.nm (metadataHead (atContext s.machine 1)+j.val) =
      buffers.nr (childMetadataRegisters[j.val]'j.isLt))
    (savedPC : buffers.nr 54 = schedulerChildEntry lead.length decomposer ch.machine.pc)
    (bufferFloor : buffers.nr 56 = s.machine.nr 56) (nat : buffers.nm = s.machine.nm) (real : buffers.rm = s.machine.rm)
    (separateN : buffers.nr 17+buffers.nr 21 ≤ buffers.nr 19) (separateR : buffers.nr 18+buffers.nr 22 ≤ buffers.nr 20)
    (roomN : buffers.nr 19+4 ≤ buffers.nr 56) (roomR : buffers.nr 20+1 ≤ buffers.nr 56)
    (safeN : 3*s.machine.nm 0 < buffers.nr 19) (safeR : s.machine.nm 0 < buffers.nr 20)
    (fits : 1 < 2^s.machine.nr 2) (slotsFit : 1 ≤ slots)
    (logBase : s.machine.nr 38 = ledgerLogAddress (s.machine.nr 2) (s.machine.nr 56) 0)
    (logStride : s.machine.nr 41 = 8*2^s.machine.nr 2)
    (stream : tapes ⟨1,by omega⟩ = fun i => rootTape (ch.history.2.2.length+i))
    (more : ∃ i, ch.outputs.length < ((onlineStep decomposer n m 0 T φ G false rootStrategy rootTape)^[i] ch).outputs.length)
    (decode : ∀ i, let v := (onlineStep decomposer n m 0 T φ G false rootStrategy rootTape)^[i] ch
      v.done = false → v.machine.halted = false → decomposer[v.machine.pc]? = some .yield → v.outputs = ch.outputs →
      ∃ edits, decodeEdits (readOutput v.machine).length (readOutput v.machine) = some edits)
    (parkSupported : ∀ i, let v := (onlineStep decomposer n m 0 T φ G false rootStrategy rootTape)^[i] ch
      v.done = false → v.machine.halted = false → decomposer[v.machine.pc]? = some .yield → v.outputs = ch.outputs →
      RegistersSupported regs (pausedYield decomposer n m 0 T φ G false rootTape v).machine)
    (rootSpace : 3*s.machine.nm 0 < metadataHead (atContext s.machine 1))
    (rootMetadata : metadataHead (atContext s.machine 1)+9 ≤ s.machine.nr 56)
    (afterMetadata : ∀ j, 17 ≤ j → j ≤ 20 → metadataHead (atContext s.machine 1)+9 ≤ buffers.nr j)
    (childMetadata : ∀ b ∈ batches, metadataHead (atContext s.machine (ledger.slot b.start.key))+9 ≤ buffers.nr 19 ∧
      metadataHead (atContext s.machine (ledger.slot b.start.key))+9 ≤ s.machine.nr 56)
    (marks : ∀ key, s.machine.nm (frameRemovalAddress (s.machine.nr 2) (s.machine.nr 56) key) = 0),
    let P := compiledSchedulerChild lead callback decomposer tail
    let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance (fun q => popActivationTape (schedulerActiveSlot slots q))
    ∃ (k ticks : ℕ) (edits : List PieceEdit),
      let v := (onlineStep decomposer n m 0 T φ G false rootStrategy rootTape)^[k] ch
      let paused := pausedYield decomposer n m 0 T φ G false rootTape v
      let frame := readOutput paused.machine
      let t := (routed^[ticks] (s,tapes)).1
      ticks ≤ (2*before.length+3)+(3+((if add then 41 else 24)+
        (24+regs.length*(4*s.machine.nr 2+11)+((if add then 7 else 3)+1))))+
        (k*(4*s.machine.nr 2+18)+2+(regs.length*(4*s.machine.nr 2+11)+24+(2*(4*s.machine.nr 2+6)+8)+3)) ∧
      t.outputs = s.outputs ∧ t.G = s.G ∧ t.work = s.work+ticks ∧
      paused.outputs = ch.outputs ++ [⟨s.G,frame,v.work+1⟩] ∧ StoredChild regs t.machine paused.machine ∧
      v.done = false ∧ v.machine.halted = false ∧ decomposer[v.machine.pc]? = some .yield ∧
        v.outputs = ch.outputs ∧ decodeEdits frame.length frame = some edits ∧
      (∃ ready : SchedulerPassInvariant regs scan paused.machine.pc (s.machine.nr 2) 1 (s.machine.nr 56) frame
        ⟨frameRecordCount edits,(fun _ => 0),batches⟩ edits t,
          ready.pieces.paused = ledger.paused ∧ ready.pieces.slot = ledger.slot) ∧
      (routed^[ticks] (s,tapes)).2 = Function.update tapes ⟨1,by omega⟩ (fun i => rootTape (v.history.2.2.length+i)) ∧
      (∀ j, j ∈ ([38,41,57,58,59,63] : List ℕ) → t.machine.nr j = s.machine.nr j) ∧
      t.machine.nr 61 = 2*2^s.machine.nr 2 ∧
      (∀ i < s.machine.nr 56,
        (i < metadataHead (atContext s.machine 1) ∨ metadataHead (atContext s.machine 1)+9 ≤ i) →
        (i < buffers.nr 19 ∨ buffers.nr 19+4 ≤ i) → i ≠ buffers.nr 20 →
        t.machine.nm i = s.machine.nm i ∧ t.machine.rm i = s.machine.rm i) ∧
      (∀ ctx < 2^s.machine.nr 2, 2 ≤ ctx → ∀ i,
        contextBankView t.machine.nm (s.machine.nr 56) (s.machine.nr 2) ctx i =
          contextBankView s.machine.nm (s.machine.nr 56) (s.machine.nr 2) ctx i ∧
        contextBankView t.machine.rm (s.machine.nr 56) (s.machine.nr 2) ctx i =
          contextBankView s.machine.rm (s.machine.nr 56) (s.machine.nr 2) ctx i) ∧
      (∀ full seen, unreadActivationTapes full seen = tapes →
        let counter := routedReadStep (schedulerDrawStates P) (schedulerActiveSlot slots) advance full
        let slot : Fin (slots+1) := ⟨1,by omega⟩
        counter^[ticks] (s,seen) = (t,Function.update seen slot
          (seen slot+(paused.history.2.2.length-ch.history.2.2.length)))) ∧
      ∃ nextBuffer : ArithmeticState,
        nextBuffer.nm = t.machine.nm ∧ nextBuffer.rm = t.machine.rm ∧ nextBuffer.nr 56 = t.machine.nr 56 ∧
        nextBuffer.nr 54 = schedulerChildEntry lead.length decomposer paused.machine.pc ∧
        (∀ j, 17 ≤ j → j ≤ 22 → nextBuffer.nr j = buffers.nr j) ∧
        ChildInputArrays nextBuffer n m φ G s.message ∧
        (∀ j : Fin 9, t.machine.nm (metadataHead (atContext t.machine 1)+j.val) =
          nextBuffer.nr (childMetadataRegisters[j.val]'j.isLt)) ∧
        Nonempty (SchedulerRootVisit (fun i => ((routed^[i]) (s,tapes)).1)
          ((2*before.length+3)+(3+((if add then 41 else 24)+(24+regs.length*(4*s.machine.nr 2+11)+((if add then 7 else 3)+1)))))
          callback lead.length (schedulerChildEntry lead.length decomposer decomposer.length) 1 ticks regs paused.machine.pc) ∧
        t.machine.rr 62 = s.machine.rr 62) ∧
  (∀ {P pre post : OnlineProgram} {regs : List (Bool × ℕ)} {dispatch nativePC slots n m T : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {q : InteractionState} {unread : Fin (slots+1) → BucketTape}
    (ω : BucketTape)
    (layout : P = pre++schedulerDecompositionCallback pre.length dispatch regs++post)
    (pc : q.machine.pc = pre.length) (live : q.machine.halted = false) (running : q.done = false)
    (slotFits : q.machine.nr 1 < 2^q.machine.nr 2)
    (supported : RegistersSupported regs (activeChildState q.machine nativePC))
    (metadataRoom : metadataHead q.machine+9 ≤ q.machine.nr 56)
    (dispatchAfter : pre.length < dispatch),
    let ticks := regs.length*(4*q.machine.nr 2+11)+24+(2*(4*q.machine.nr 2+6)+8)+3
    let raw := onlineStep P n m 0 T ε G false S ω
    let step := bernsteinRoutedStep slots P n m T ε G S
    (raw^[ticks] q).history.2.2 = q.history.2.2 ∧
    (∀ i < ticks,
      let current := (step^[i] (q,unread)).1
      pre.length ≤ current.machine.pc ∧
      current.machine.pc < pre.length+(schedulerDecompositionCallback pre.length dispatch regs).length ∧
      current ∉ schedulerDrawStates P ∧ (0 < i → pre.length < current.machine.pc))) ∧
  (∀ {P : OnlineProgram} {slots rootCallback childCallback resume n m T ticks time : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full : Fin (slots+1) → BucketTape}
    {s : InteractionState} {unread : Fin (slots+1) → BucketTape}
    {root : Fin (slots+1)} {previous next : History}
    (run : BernsteinRootRunTrace P slots rootCallback childCallback resume n m T ticks
      ε G S full s unread root previous next)
    (parked : BernsteinSlotObservation P slots rootCallback childCallback resume n m T ε G S full root previous time)
    (position : BernsteinCheckpointTime P slots n m T ε G S full time (s,unread))
    (ordinal : childYieldCount next = childYieldCount previous+1)
    (moreDraws : previous.2.2.length ≤ next.2.2.length)
    (transcript : ∀ i < next.2.2.length, full root i = replayTape next i),
    BernsteinSlotObservation P slots rootCallback childCallback resume n m T ε G S full root next (ticks+time)) ∧
  (∀ {P : OnlineProgram} {slots rootCallback childCallback resume n m T ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full : Fin (slots+1) → BucketTape}
    {s : InteractionState} {unread : Fin (slots+1) → BucketTape}
    {root : Fin (slots+1)} {previous next : History}
    {regs : List (Bool × ℕ)} {batches : List PieceBatch}
    {prior : SchedulerLiveLedger regs batches s.machine}
    (old : BernsteinPublicObservations P slots rootCallback childCallback resume n m T ε G S full
      s prior unread root previous)
    (run : BernsteinRootRunTrace P slots rootCallback childCallback resume n m T ticks
      ε G S full s unread root previous next)
    (rootSlot : root.val = 1)
    (returned : SchedulerLiveLedger regs batches
      ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1.machine)
    (matching : ∀ b ∈ batches, returned.slot b.start.key = prior.slot b.start.key ∧
      returned.paused b.start.key = prior.paused b.start.key)
    (allocation : ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1.machine.nr 59 =
      s.machine.nr 59)
    (rootAllocated : 1 < s.machine.nr 59)
    (ordinal : childYieldCount next = childYieldCount previous+1)
    (moreDraws : previous.2.2.length ≤ next.2.2.length)
    (transcript : ∀ i < next.2.2.length, full root i = replayTape next i),
    let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)
    BernsteinPublicObservations P slots rootCallback childCallback resume n m T ε G S full
      t.1 returned t.2 root next) ∧
  (∀ {P : OnlineProgram} {slots pieceEntry n m T time ticks mount callback lo hi : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy}
    {full unread : Fin (slots+1) → BucketTape} {s : InteractionState}
    (prior : BernsteinReplayReach P slots pieceEntry n m T ε G S full time s unread)
    (visit : SchedulerPrivateVisit
      (fun i => ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1)
      mount callback lo hi 1 ticks)
    (rootContext : ∀ i, mount ≤ i → i < visit.index →
      ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1.machine.nr 1 = 1)
    (before : BernsteinQuiet P slots n m T ε G S (s,unread) mount [pieceEntry])
    (after : BernsteinQuiet P slots n m T ε G S
      ((bernsteinRoutedStep slots P n m T ε G S)^[visit.index] (s,unread))
      (ticks-visit.index) [pieceEntry])
    (allocation : s.machine.nr 59 ≤
      ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1.machine.nr 59)
    (rootAllocated : 1 < ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1.machine.nr 59),
    let endpoint := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)
    BernsteinReplayReach P slots pieceEntry n m T ε G S full (ticks+time) endpoint.1 endpoint.2) ∧
  (∀ {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (lead tail decomposer callbackPre callbackPost pre post resumePre resumePost : OnlineProgram)
    (regs : List (Bool × ℕ)) (before after : List ℕ) (callback scan slots n m T : ℕ)
    (ε φ : ℝ) (G : Graph) (S strategy : Strategy) (ω tape : BucketTape)
    (s root : InteractionState) (unread : Fin (slots+1) → BucketTape) (rootSlot : 1 ≤ slots)
    (batches : List PieceBatch) (ledger : SchedulerLiveLedger regs batches s.machine)
    (cursor : BernsteinRootBuffers decomposer lead.length regs n m φ G s.machine root.machine)
    (source : BernsteinSourceYield decomposer n m T φ G strategy tape root)
    (park : compiledSchedulerChild lead callback decomposer tail =
      callbackPre++schedulerDecompositionCallback callbackPre.length scan regs++callbackPost)
    (callbackAt : callbackPre.length = callback)
    (publish : compiledSchedulerChild lead callback decomposer tail = pre++schedulerPublishCode pre.length resumePre.length regs++post)
    (resume : compiledSchedulerChild lead callback decomposer tail = resumePre++
      (resumeDispatchCode resumePre.length (before++schedulerChildEntry lead.length decomposer root.machine.pc::after)).map .core++resumePost)
    (ordered : ∀ p ∈ before, p < schedulerChildEntry lead.length decomposer root.machine.pc)
    (pc : s.machine.pc = pre.length+1) (live : s.machine.halted = false) (running : s.done = false)
    (add : Bool) (id u v : ℕ) (message : s.message = forwardedMessage add id u v 1)
    (rootGraph : (resumeYield n m 0 T false root s.message).G = s.G)
    (rootMessage : (resumeYield n m 0 T false root s.message).message = s.message)
    (supported : RegistersSupported regs (activeChildState s.machine 0))
    (safeN : 3*s.machine.nm 0 < cursor.buffer.nr 19) (safeR : s.machine.nm 0 < cursor.buffer.nr 20)
    (fits : 1 < 2^s.machine.nr 2)
    (logBase : s.machine.nr 38 = ledgerLogAddress (s.machine.nr 2) (s.machine.nr 56) 0)
    (logStride : s.machine.nr 41 = 8*2^s.machine.nr 2)
    (stream : unread ⟨1,by omega⟩ = fun i => tape (root.history.2.2.length+i))
    {C : ℝ} {pieces : List PieceBatch} (matched : List.Forall₂ SamplerMatchesPiece pieces batches)
    (B : ResourceBounds) (η : ℝ) (strength maxBirth limit : ℕ)
    (archive : BernsteinSamplerArchive strength maxBirth slots B η ledger unread authority)
    (banks : BernsteinReplayMemory false limit s.machine s.machine)
    (sourcePath : BernsteinSourceContinuation decomposer n m T C φ G strategy tape root pieces)
    (unitPrefix : ∀ j ≤ source.tick, UnweightedInput (interaction decomposer n m 0 T φ G false strategy tape j).G)
    (currentUnit : UnweightedInput s.G) (rootActive : (resumeYield n m 0 T false root s.message).done = false)
    (parkSupported : ∀ i,
      let ch := resumeYield n m 0 T false root s.message
      let z := (onlineStep decomposer n m 0 T φ G false strategy tape)^[i] ch
      z.done = false → z.machine.halted = false → decomposer[z.machine.pc]? = some .yield → z.outputs = ch.outputs →
      RegistersSupported regs (pausedYield decomposer n m 0 T φ G false tape z).machine)
    (rootSpace : 3*s.machine.nm 0 < metadataHead (atContext s.machine 1))
    (rootMetadata : metadataHead (atContext s.machine 1)+9 ≤ s.machine.nr 56)
    (afterMetadata : ∀ j, 17 ≤ j → j ≤ 20 → metadataHead (atContext s.machine 1)+9 ≤ cursor.buffer.nr j)
    (childMetadata : ∀ b ∈ batches, metadataHead (atContext s.machine (ledger.slot b.start.key))+9 ≤ cursor.buffer.nr 19 ∧
      metadataHead (atContext s.machine (ledger.slot b.start.key))+9 ≤ s.machine.nr 56)
    (marks : ∀ k, s.machine.nm (frameRemovalAddress (s.machine.nr 2) (s.machine.nr 56) k) = 0)
    (confirmDelivery :
      let P := compiledSchedulerChild lead callback decomposer tail
      let step := bernsteinRoutedStep slots P n m T ε G S
      let ticks := 3+((if add then 41 else 24)+(24+regs.length*(4*s.machine.nr 2+11)+((if add then 7 else 3)+1)))
      let delivered := (step^[ticks] (s,unread)).1
      delivered.machine.pc = resumePre.length → delivered.done = false → delivered.machine.halted = false →
      delivered.machine.nr 1 = 1 → ChildInputArrays delivered.machine n m φ G s.message →
      strategy root.history = s.message),
    bernsteinNativeRootUpdateSpec (authority := authority) lead tail decomposer callbackPre callbackPost pre post resumePre resumePost
      regs before after callback scan slots n m T ε φ G S strategy ω tape s root unread rootSlot batches ledger
      cursor source park callbackAt publish resume ordered pc live running add id u v message rootGraph
      rootMessage supported safeN safeR fits logBase logStride stream (C := C) (pieces := pieces) matched
      B η strength maxBirth limit archive banks sourcePath unitPrefix currentUnit rootActive parkSupported
      rootSpace rootMetadata afterMetadata childMetadata marks confirmDelivery) := by sorry

end AdaptiveRefresh.Main.Reduction
