-- Prove2me | Theorems.hex_21.hex_6b.Thm_AdaptiveRefresh_Main_Reduction_scheduler_later_frame_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_later_frame_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-17T00:15:18.138483+00:00
-- url     : https://prove2.me/theorems/216b8a9b-0979-5cc9-86fb-9e028867803e
-- title:
--   The installed scheduler enters and runs a later replay frame
-- statement:
--   The update gate preserves the replay state, the certified edit loop preserves its accounts, and the public yield carries the tape-position witness.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_24.hex_69.Def_AdaptiveRefresh_Main_Reduction_SchedulerLaterFrame

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false

open VehicleRoutingSurvey.Routing
open MeasureTheory

open private eraseFromPiece from Definitions.hex_94.hex_20.Def_AdaptiveRefresh_Main_Reduction_PieceBatches

namespace AdaptiveRefresh.Main.Reduction

theorem scheduler_later_frame_specifications :
  (∀ (start : ℕ) (addresses : List ℕ) (code : OnlineProgram),
    (bernsteinGuardAddresses start addresses code).length = code.length) ∧
  (∀ (start : ℕ) (addresses : List ℕ) (left right : OnlineProgram),
    bernsteinGuardAddresses start addresses (left++right) =
      bernsteinGuardAddresses start addresses left ++ bernsteinGuardAddresses (start+left.length) addresses right) ∧
  (∀ (start : ℕ) (addresses : List ℕ) (code : OnlineProgram)
    (outside : ∀ pc ∈ addresses, pc < start ∨ start+code.length ≤ pc),
    bernsteinGuardAddresses start addresses code = code) ∧
  (∀ (P : OnlineProgram) (addresses : List ℕ) (n m T : ℕ) (ε : ℝ) (G : Graph)
    (S : Strategy) (ω : BucketTape) (s : InteractionState) (ticks : ℕ),
    let guarded := onlineStep (bernsteinGuardAddresses 0 addresses P) n m 0 T ε G false S ω
    let installed := onlineStep P n m 0 T ε G false S ω
    let endpoint := guarded^[ticks] s
    endpoint.done = false → endpoint.machine.halted = false →
      (∀ i ≤ ticks, installed^[i] s = guarded^[i] s) ∧
      (∀ i < ticks, (installed^[i] s).machine.pc ∉ addresses)) ∧
  (∀ {P gatePre gatePost : OnlineProgram}
    {normalize prepass childPC bits floor slots n m T : ℕ} {regs : List (Bool × ℕ)}
    {ε : ℝ} {G rows : Graph} {S : Strategy} {ω : BucketTape}
    {scan : FrameScanState} {edits : List PieceEdit} {s : InteractionState}
    {tapes : Fin (slots+1) → BucketTape}
    (layout : P = gatePre++[.core (.natConst 8 0),.core (.natBranch 63 8 normalize prepass)]++gatePost)
    (ready : SchedulerPassInvariant regs gatePre.length childPC bits 1 floor rows scan edits s)
    (tag : s.machine.nr 63 = 2),
    let t := (bernsteinRoutedStep slots P n m T ε G S)^[2] (s,tapes)
    t.1 = {s with machine := t.1.machine,work := s.work+2} ∧ t.2 = tapes ∧
      ∃ next : SchedulerPassInvariant regs prepass childPC bits 1 floor rows scan edits t.1,
        next.pieces.paused = ready.pieces.paused ∧ next.pieces.slot = ready.pieces.slot ∧
        SchedulerAdministrativeFrame s.machine t.1.machine ∧ t.1.machine.nr 63 = 2) ∧
  (∀ {pieces samplers : List PieceBatch}
    (matched : List.Forall₂ SamplerMatchesPiece pieces samplers) (edits : List PieceEdit)
    {next : List ExpanderPiece} (valid : applyPieceEdits (pieces.map PieceBatch.checkpoint) edits = some next),
    applyPieceEdits (samplers.map PieceBatch.checkpoint) edits =
      some ((edits.foldl advancePieceBatches samplers).map PieceBatch.checkpoint)) ∧
  (∀ {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (P gatePre gatePost : OnlineProgram) (regs : List (Bool × ℕ))
    (normalize prepass childPC bits floor slots limit n m T strength maxBirth : ℕ)
    (ε C φ η : ℝ) (B : ResourceBounds) (G : Graph) (S : Strategy) (ω : BucketTape)
    (s : InteractionState) (tapes : Fin (slots+1) → BucketTape) (frame : Snapshot) (later : List Snapshot)
    (pieces samplers : List PieceBatch) (edits : List PieceEdit)
    (layout : P = gatePre++[.core (.natConst 8 0),.core (.natBranch 63 8 normalize prepass)]++gatePost)
    (ready : SchedulerPassInvariant regs gatePre.length childPC bits 1 floor frame.H
      ⟨frameRecordCount edits,fun _ => 0,samplers⟩ edits s)
    (decoded : decodeEdits frame.H.length frame.H = some edits) (tag : s.machine.nr 63 = 2)
    (certified : ValidDecompositionTrace C φ n m (pieces.map PieceBatch.checkpoint) (frame::later))
    (matched : List.Forall₂ SamplerMatchesPiece pieces samplers)
    (archive : BernsteinSamplerArchive strength maxBirth slots B η ready.pieces tapes authority)
    (banks : BernsteinReplayMemory false limit s.machine s.machine),
    let t := (bernsteinRoutedStep slots P n m T ε G S)^[2] (s,tapes)
    ∃ next : SchedulerPassInvariant regs prepass childPC bits 1 floor frame.H
        ⟨frameRecordCount edits,fun _ => 0,samplers⟩ edits t.1,
      t.1 = {s with machine := t.1.machine,work := s.work+2} ∧ t.2 = tapes ∧
      BernsteinSamplerArchive strength maxBirth slots B η next.pieces t.2 authority ∧
      BernsteinReplayMemory false limit s.machine t.1.machine ∧
      applyPieceEdits (samplers.map PieceBatch.checkpoint) edits =
        some ((edits.foldl advancePieceBatches samplers).map PieceBatch.checkpoint) ∧
      ValidDecomposition C φ n m frame.G ((edits.foldl advancePieceBatches pieces).map PieceBatch.checkpoint) ∧
      ValidDecompositionTrace C φ n m ((edits.foldl advancePieceBatches pieces).map PieceBatch.checkpoint) later ∧
      List.Forall₂ SamplerMatchesPiece (edits.foldl advancePieceBatches pieces) (edits.foldl advancePieceBatches samplers) ∧
      SchedulerAdministrativeFrame s.machine t.1.machine ∧ t.1.machine.nr 63 = 2 ∧
      next.pieces.paused = ready.pieces.paused ∧ next.pieces.slot = ready.pieces.slot) ∧
  (∀ {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (P gatePre gatePost : OnlineProgram) (regs : List (Bool × ℕ))
    (normalize prepass childPC bits floor slots limit n m T strength maxBirth absolute : ℕ)
    (ε C φ η : ℝ) (B : ResourceBounds) (G : Graph) (S : Strategy) (ω : BucketTape)
    (s : InteractionState) (tapes full : Fin (slots+1) → BucketTape)
    (frame : Snapshot) (later : List Snapshot) (pieces samplers : List PieceBatch) (edits : List PieceEdit)
    (layout : P = gatePre++[.core (.natConst 8 0),.core (.natBranch 63 8 normalize prepass)]++gatePost)
    (ready : SchedulerPassInvariant regs gatePre.length childPC bits 1 floor frame.H
      ⟨frameRecordCount edits,fun _ => 0,samplers⟩ edits s)
    (decoded : decodeEdits frame.H.length frame.H = some edits) (tag : s.machine.nr 63 = 2)
    (certified : ValidDecompositionTrace C φ n m (pieces.map PieceBatch.checkpoint) (frame::later))
    (matching : List.Forall₂ SamplerMatchesPiece pieces samplers)
    (archive : BernsteinSamplerArchive strength maxBirth slots B η ready.pieces tapes authority)
    (banks : BernsteinReplayMemory false limit s.machine s.machine)
    (position : BernsteinCheckpointTime P slots n m T ε G S full absolute (s,tapes)),
    let t := (bernsteinRoutedStep slots P n m T ε G S)^[2] (s,tapes)
    ∃ next : SchedulerPassInvariant regs prepass childPC bits 1 floor frame.H
        ⟨frameRecordCount edits,fun _ => 0,samplers⟩ edits t.1,
      BernsteinCheckpointTime P slots n m T ε G S full (2+absolute) t ∧
      t.1.outputs = s.outputs ∧ t.1.G = s.G ∧ t.1.work = s.work+2 ∧ t.2 = tapes ∧
      BernsteinSamplerArchive strength maxBirth slots B η next.pieces t.2 authority ∧
      BernsteinReplayMemory false limit s.machine t.1.machine ∧
      applyPieceEdits (samplers.map PieceBatch.checkpoint) edits =
        some ((edits.foldl advancePieceBatches samplers).map PieceBatch.checkpoint) ∧
      ValidDecomposition C φ n m frame.G ((edits.foldl advancePieceBatches pieces).map PieceBatch.checkpoint) ∧
      ValidDecompositionTrace C φ n m ((edits.foldl advancePieceBatches pieces).map PieceBatch.checkpoint) later ∧
      List.Forall₂ SamplerMatchesPiece (edits.foldl advancePieceBatches pieces) (edits.foldl advancePieceBatches samplers) ∧
      SchedulerAdministrativeFrame s.machine t.1.machine ∧ t.1.machine.nr 63 = 2 ∧
      next.pieces.paused = ready.pieces.paused ∧ next.pieces.slot = ready.pieces.slot) ∧
  (∀ {P pre post : OnlineProgram} {normalize prepass slots n m T : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy}
    {s : InteractionState} {unread : Fin (slots+1) → BucketTape} {«protected» : List ℕ}
    (ω : BucketTape)
    (layout : P = pre++[.core (.natConst 8 0),.core (.natBranch 63 8 normalize prepass)]++post)
    (atGate : s.machine.pc = pre.length) (running : s.done = false) (live : s.machine.halted = false)
    (first : pre.length ∉ «protected») (second : pre.length+1 ∉ «protected»),
    BernsteinQuiet P slots n m T ε G S (s,unread) 2 «protected») ∧
  (∀ {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (P scanPre scanPost replayPre replayPost retirePre retirePost : OnlineProgram)
    (regs : List (Bool × ℕ))
    (gate erase birth childPC bits floor slots limit n m T strength maxBirth birthRate eraseRate : ℕ)
    (ε η : ℝ) (B : ResourceBounds) (G rows : Graph) (S : Strategy) (ω : BucketTape)
    (edits : List PieceEdit) (batches : List PieceBatch)
    (s : InteractionState) (tapes : Fin (slots+1) → BucketTape) (origin : ArithmeticState)
    (baseRecords baseWork inputBase : ℕ)
    (scanBlock : P = scanPre++(schedulerFramePrepassCode scanPre.length retirePre.length replayPre.length).map .core++scanPost)
    (retireBlock : P = retirePre++schedulerRetireCode retirePre.length scanPre.length++retirePost)
    (replayBlock : P = replayPre++(schedulerFrameReplayCode replayPre.length gate erase birth).map .core++replayPost)
    (coordinator : ℕ) (scanAbove : coordinator ≤ scanPre.length)
    (retireAbove : coordinator ≤ retirePre.length) (replayAbove : coordinator ≤ replayPre.length)
    («protected» : List ℕ)
    (protection : BernsteinCoordinatorProtection «protected»
      scanPre.length (schedulerFramePrepassCode scanPre.length retirePre.length replayPre.length).length
      retirePre.length (schedulerRetireCode retirePre.length scanPre.length).length
      replayPre.length (schedulerFrameReplayCode replayPre.length gate erase birth).length)
    (fits : 1 < 2^bits) (decoded : decodeEdits rows.length rows = some edits)
    (valid : applyPieceEdits (batches.map PieceBatch.checkpoint) edits =
      some ((edits.foldl advancePieceBatches batches).map PieceBatch.checkpoint))
    (ready : SchedulerPassInvariant regs scanPre.length childPC bits 1 floor rows
      ⟨frameRecordCount edits,fun _ => 0,batches⟩ edits s)
    (archive : BernsteinSamplerArchive strength maxBirth slots B η ready.pieces tapes authority)
    (memory : BernsteinReplayMemory false limit origin s.machine)
    (allocation : s.machine.nr 59+edits.countP PieceEdit.creates ≤ limit)
    (Keep : InteractionState → (Fin (slots+1) → BucketTape) → Prop)
    (keepInitially : Keep s tapes)
    (keepAdmin : ∀ q unread ticks, Keep q unread → 3*q.machine.nm 0 < 8*2^bits →
      let r := (onlineStep P n m 0 T ε G false S ω)^[ticks] q
      r.history.2.2 = q.history.2.2 → SchedulerAdministrativeFrame q.machine r.machine →
      (∀ i < ticks, coordinator ≤ ((onlineStep P n m 0 T ε G false S ω)^[i] q).machine.pc) → Keep r unread)
    (Observe : ∀ (q : InteractionState) {children : List PieceBatch},
      SchedulerLiveLedger regs children q.machine → (Fin (slots+1) → BucketTape) → Prop)
    (observeInitially : Observe s ready.pieces tapes)
    (observeAdmin : ∀ q unread ticks {before after : List PieceBatch}
      (old : SchedulerLiveLedger regs before q.machine),
      let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] q
      ∀ next : SchedulerLiveLedger regs after t.machine,
      Observe q old unread → 3*q.machine.nm 0 < 8*2^bits →
      q.machine.nr 2 = bits → q.machine.nr 56 = floor → q.machine.nr 57 = 8*2^bits →
      t.history.2.2 = q.history.2.2 → SchedulerAdministrativeFrame q.machine t.machine →
      (∀ b ∈ after, b ∈ before ∧ next.slot b.start.key = old.slot b.start.key ∧
        next.paused b.start.key = old.paused b.start.key) →
      (∀ i < ticks, let pc := ((onlineStep P n m 0 T ε G false S ω)^[i] q).machine.pc
        coordinator ≤ pc ∧ pc ∉ «protected») →
      Observe t next unread)
    (Lifetime : ∀ {pieces : List PieceBatch} {q : ArithmeticState},
      SchedulerLiveLedger regs pieces q → List ChildWorkAccount → Prop)
    (lifetimeAdmin : ∀ {before after : List PieceBatch} {q r : ArithmeticState}
      (old : SchedulerLiveLedger regs before q) (next : SchedulerLiveLedger regs after r) entries,
      r.nr 59 = q.nr 59 →
      (∀ b ∈ after, b ∈ before ∧ next.slot b.start.key = old.slot b.start.key ∧
        next.paused b.start.key = old.paused b.start.key) →
      Lifetime old entries → Lifetime next entries)
    (initialAccount : BernsteinReplayAccount birthRate eraseRate baseRecords baseWork inputBase 0 0 s.machine)
    (initialLifetime : Lifetime ready.pieces initialAccount.charge.charge.accounts)
    (arenaFloor : floor = 32*2^bits) (packed : 3*(limit*maxBirth+1) < 8*2^bits)
    (arenaRegisters : ∀ q unread, Keep q unread → q.machine.nr 57 = 8*2^bits ∧ q.machine.nr 41 = 8*2^bits)
    (create : ∀ scan key parents edges rest q unread records spent
      (state : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows scan (.create key parents edges::rest) q),
      .create key parents edges ∈ edits →
      BernsteinReplayEdits scan (.create key parents edges::rest) (edits.foldl advancePieceBatches batches) →
      BernsteinSamplerArchive strength maxBirth slots B η state.pieces unread authority →
      BernsteinReplayMemory false limit origin q.machine → Keep q unread → Observe q state.pieces unread →
      q.machine.nr 59+(.create key parents edges::rest).countP PieceEdit.creates ≤ limit →
      .remove key ∉ rest →
      records+pieceEditRecords (.create key parents edges) ≤ frameRecordCount edits →
      ∀ account : BernsteinReplayAccount birthRate eraseRate baseRecords baseWork inputBase records spent q.machine,
      Lifetime state.pieces account.charge.charge.accounts →
      Nonempty (Bernstein59EditReceipt (authority := authority) P regs replayPre.length childPC
        bits floor slots limit n m T strength maxBirth birthRate eraseRate ε η B G rows S origin Keep Observe Lifetime
        baseRecords baseWork inputBase records spent scan (.create key parents edges) rest q unread))
    (delete : ∀ scan key id rest q unread records spent
      (state : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows scan (.eraseEdge key id::rest) q),
      .eraseEdge key id ∈ edits →
      BernsteinReplayEdits scan (.eraseEdge key id::rest) (edits.foldl advancePieceBatches batches) →
      BernsteinSamplerArchive strength maxBirth slots B η state.pieces unread authority →
      BernsteinReplayMemory false limit origin q.machine → Keep q unread → Observe q state.pieces unread →
      q.machine.nr 59+(.eraseEdge key id::rest).countP PieceEdit.creates ≤ limit →
      .remove key ∉ rest →
      ∀ account : BernsteinReplayAccount birthRate eraseRate baseRecords baseWork inputBase records spent q.machine,
      Lifetime state.pieces account.charge.charge.accounts →
      Nonempty (Bernstein59EditReceipt (authority := authority) P regs replayPre.length childPC
        bits floor slots limit n m T strength maxBirth birthRate eraseRate ε η B G rows S origin Keep Observe Lifetime
        baseRecords baseWork inputBase records spent scan (.eraseEdge key id) rest q unread)),
    ∃ ticks, let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,tapes)
      ∃ finished : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows
          ⟨0,fun _ => 0,edits.foldl advancePieceBatches batches⟩ [] t.1,
        BernsteinSamplerArchive strength maxBirth slots B η finished.pieces t.2 authority ∧
        BernsteinReplayMemory false limit origin t.1.machine ∧ t.1.outputs = s.outputs ∧ t.1.G = s.G ∧
        t.1.machine.nr 59 ≤ s.machine.nr 59+edits.countP PieceEdit.creates ∧
        Keep t.1 t.2 ∧ ∃ administrative active,
          t.1.work = s.work+administrative+active ∧
          administrative ≤ (28*bits+158)*edits.length+(8*bits+75)*ready.pieces.retirementRows edits+(8*bits+25) ∧
          (∃ account : BernsteinReplayAccount birthRate eraseRate baseRecords baseWork inputBase
            (frameRecordCount edits) active t.1.machine, Lifetime finished.pieces account.charge.charge.accounts) ∧
          Observe t.1 finished.pieces t.2) ∧
  (∀ {P : OnlineProgram} {slots entry n m T time : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {full unread : Fin (slots+1) → BucketTape} {s : InteractionState}
    (reach : BernsteinReplayReach P slots entry n m T ε G S full time s unread)
    (running : s.done = false),
    s.outputs.length < T+1) ∧
  (∀ {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    {P replayPre replayPost gatePre gatePost restorePre restorePost publishPre publishPost : OnlineProgram}
    {regs : List (Bool × ℕ)} {erase birth resume bits floor slots n m T maxBirth strength childPC : ℕ}
    {ε C φ A : ℝ} {B : ResourceBounds} {G : Graph} {S : Strategy}
    {s : InteractionState} {unread : Fin (slots+1) → BucketTape}
    (ω : BucketTape)
    (ready : BernsteinReplayExit replayPre.length regs C φ ε A B bits floor slots n m maxBirth strength childPC s unread authority)
    (replay : P = replayPre++(schedulerFrameReplayCode replayPre.length gatePre.length erase birth).map .core++replayPost)
    (gate : P = gatePre++[.core (.natConst 8 1),.core (.natBranch 63 8 restorePre.length publishPre.length)]++gatePost)
    (restore : P = restorePre++(schedulerInitialRestoreCode restorePre.length publishPre.length).map .core++restorePost)
    (publish : P = publishPre++schedulerPublishCode publishPre.length resume regs++publishPost)
    («protected» : List ℕ)
    (replayOutside : ∀ pc ∈ «protected», pc < replayPre.length ∨
      replayPre.length+(schedulerFrameReplayCode replayPre.length gatePre.length erase birth).length ≤ pc)
    (gateOutside : ∀ pc ∈ «protected», pc < gatePre.length ∨ gatePre.length+2 ≤ pc)
    (restoreOutside : ∀ pc ∈ «protected», pc < restorePre.length ∨
      restorePre.length+(schedulerInitialRestoreCode restorePre.length publishPre.length).length ≤ pc)
    (publishOutside : publishPre.length ∉ «protected»),
    BernsteinQuiet P slots n m T ε G S (s,unread) (bernsteinReplayExitTicks s.machine+1) «protected») ∧
  (∀ {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    {P replayPre replayPost gatePre gatePost restorePre restorePost publishPre publishPost : OnlineProgram}
    {regs : List (Bool × ℕ)} {erase birth resume bits floor slots n m T maxBirth strength childPC pieceEntry : ℕ}
    {ε C φ A : ℝ} {B : ResourceBounds} {G : Graph} {S : Strategy}
    {s : InteractionState} {unread : Fin (slots+1) → BucketTape}
    (ω : BucketTape)
    (ready : BernsteinReplayExit replayPre.length regs C φ ε A B bits floor slots n m maxBirth strength childPC s unread authority)
    (replay : P = replayPre++(schedulerFrameReplayCode replayPre.length gatePre.length erase birth).map .core++replayPost)
    (gate : P = gatePre++[.core (.natConst 8 1),.core (.natBranch 63 8 restorePre.length publishPre.length)]++gatePost)
    (restore : P = restorePre++(schedulerInitialRestoreCode restorePre.length publishPre.length).map .core++restorePost)
    (publish : P = publishPre++schedulerPublishCode publishPre.length resume regs++publishPost)
    (replayAbove : pieceEntry+1 ≤ replayPre.length) (gateAbove : pieceEntry+1 ≤ gatePre.length)
    (restoreAbove : pieceEntry+1 ≤ restorePre.length) (publishAbove : pieceEntry+1 ≤ publishPre.length),
    BernsteinQuiet P slots n m T ε G S (s,unread) (bernsteinReplayExitTicks s.machine+1) [pieceEntry]) ∧
  (∀ {P decomposer : OnlineProgram} {entry pieceEntry : ℕ} {regs : List (Bool × ℕ)}
    {slots n m T maxBirth strength limit rootRate adminRate birthRate eraseRate time ticks : ℕ}
    {C φ ε : ℝ} {samplerBounds : ResourceBounds} {G : Graph} {S strategy : Strategy} {tape : BucketTape}
    {full unread : Fin (slots+1) → BucketTape} {s : InteractionState} {forbidden : List ℕ}
    {first frame : Snapshot} {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (prior : BernsteinReplayReach P slots pieceEntry n m T ε G S full time s unread)
    (quiet : BernsteinQuiet P slots n m T ε G S (s,unread) ticks forbidden)
    («protected» : pieceEntry ∈ forbidden),
    let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)
    s.machine.nr 59 ≤ t.1.machine.nr 59 →
    Nonempty (BernsteinPublicCheckpoint P decomposer entry regs C φ ε samplerBounds slots n m T maxBirth
      strength limit rootRate adminRate birthRate eraseRate G S strategy tape full first frame t.1 t.2 authority) →
    Nonempty (BernsteinPublicCheckpoint P decomposer entry regs C φ ε samplerBounds slots n m T maxBirth
      strength limit rootRate adminRate birthRate eraseRate G S strategy tape full first frame t.1 t.2 authority) ∧
      ∃ finalTime, BernsteinReplayReach P slots pieceEntry n m T ε G S full finalTime t.1 t.2) := by sorry

end AdaptiveRefresh.Main.Reduction
