-- Prove2me | Theorems.hex_1c.hex_e1.Thm_AdaptiveRefresh_Main_Reduction_scheduler_runtime_carry_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_runtime_carry_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-17T00:02:38.913736+00:00
-- url     : https://prove2.me/theorems/1ce1ebe2-7edd-58e0-a1ad-6b92ba57db66
-- title:
--   The first installed replay preserves the root and child checkpoints
-- statement:
--   Verified boundary steps retain the parked root, child inputs, source transcript, and allocation charge through the first replay and publication.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_f2.hex_e5.Def_AdaptiveRefresh_Main_Reduction_SchedulerRuntimeCarryBatch

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false

open VehicleRoutingSurvey.Routing
open private publicationSnapshot from Definitions.hex_ab.hex_84.Def_AdaptiveRefresh_Main_Reduction_SchedulerCheckpointBatch

namespace AdaptiveRefresh.Main.Reduction

theorem scheduler_runtime_carry_specifications :
  ((∀ {decomposer : OnlineProgram} {entry other n m : ℕ} {regs : List (Bool × ℕ)}
    {φ : ℝ} {G : Graph} {s root : ArithmeticState}
    (saved : BernsteinRootBuffers decomposer entry regs n m φ G s root) (same : entry = other),
    (installedRootBuffer saved same).buffer = saved.buffer) ∧
  (∀ {P : OnlineProgram} {n m T : ℕ} {φ : ℝ} {G : Graph}
    {strategy : Strategy} {tape : BucketTape} {parked : InteractionState}
    (source : BernsteinSourceYield P n m T φ G strategy tape parked),
    parked.machine.pc ≤ P.length) ∧
  (∀ {P : OnlineProgram} {n m T : ℕ} {φ : ℝ} {G : Graph}
    {strategy : Strategy} {tape : BucketTape} {parked : InteractionState}
    (source : BernsteinSourceYield P n m T φ G strategy tape parked),
    childYieldCount parked.history = parked.outputs.length ∧
      ∀ i < parked.history.2.2.length, tape i = replayTape parked.history i) ∧
  (∀ {P : OnlineProgram} {n m T : ℕ} {φ : ℝ} {G : Graph}
    {strategy : Strategy} {tape : BucketTape} {parked : InteractionState}
    (source : BernsteinSourceYield P n m T φ G strategy tape parked)
    (frame : Snapshot) (member : frame ∈ parked.outputs),
    frame.work ≤ parked.work) ∧
  (∀ {P pre post : OnlineProgram} {finish erase birth childPC bits floor n m T key : ℕ}
    {ε : ℝ} {G rows edges : Graph} {parents : List ℕ} {rest : List PieceEdit}
    {S : Strategy} {ω : BucketTape} {s : InteractionState}
    (layout : P = pre++(schedulerFrameReplayCode pre.length finish erase birth).map .core++post)
    (ready : SchedulerFrameCursor pre.length childPC bits 1 floor rows (.create key parents edges::rest) s)
    (clear : s.machine.nm (frameRemovalAddress bits floor key) = 0)
    (room : s.machine.nr 58+childInputCells parents.length edges.length ≤ floor),
    SchedulerCalibrationFrame s.machine ((onlineStep P n m 0 T ε G false S ω)^[4*bits+48] s).machine) ∧
  (∀ {child : OnlineProgram} {entry bits floor limit maxBirth : ℕ} {η : ℝ}
    {regs : List (Bool × ℕ)} {before after : List PieceBatch} {s t buffer : ArithmeticState}
    {old : SchedulerLiveLedger regs before s} {next : SchedulerLiveLedger regs after t}
    (floorAt : floor = 32*2^bits) (width : s.nr 2 = bits)
    (offset : s.nr 56 = floor) (descriptorBase : s.nr 57 = 8*2^bits)
    (packed : 3*s.nm 0 < 8*2^bits) (rootAbove : 18*2^bits ≤ buffer.nr 17)
    (frame : SchedulerAdministrativeFrame s t)
    (geometry : BernsteinSamplerGeometry child entry bits floor limit maxBirth η old)
    (arena : Nonempty (BernsteinSamplerArena floor buffer old))
    (survives : ∀ b ∈ after, b ∈ before ∧ next.slot b.start.key = old.slot b.start.key ∧
      next.paused b.start.key = old.paused b.start.key),
    BernsteinSamplerGeometry child entry bits floor limit maxBirth η next ∧
      Nonempty (BernsteinSamplerArena floor buffer next)) ∧
  (∀ {P lead tail child : OnlineProgram} {slots callback mount entry selected ticks n m T : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {start : BernsteinRoutedState slots}
    (layout : P = compiledSchedulerChild lead callback child tail) (entryAt : lead.length = entry)
    (visit : SchedulerPrivateVisit
      (fun i => ((bernsteinRoutedStep slots P n m T ε G S)^[i] start).1)
      mount callback entry (schedulerChildEntry entry child child.length) selected ticks)
    (mounted : ((bernsteinRoutedStep slots P n m T ε G S)^[mount] start).1.machine.nr 1 = selected),
    ∀ i, mount ≤ i → i < visit.index →
      ((bernsteinRoutedStep slots P n m T ε G S)^[i] start).1.machine.nr 1 = selected) ∧
  (∀ {child : OnlineProgram} {entry bits floor limit maxBirth base endAt key : ℕ}
    {η : ℝ} {parents : List ℕ} {edges : Graph} {regs : List (Bool × ℕ)}
    {batches : List PieceBatch} {s : ArithmeticState} {ledger : SchedulerLiveLedger regs batches s}
    (receipt : SchedulerParkedBirthInput child entry base endAt η parents edges
      (ledger.paused key) (ledger.buffers key))
    (baseFits : 18*2^bits ≤ base) (room : endAt ≤ floor) (allocated : endAt ≤ s.nr 58),
    BernsteinSamplerInput child entry bits floor limit maxBirth η ledger
      (initialPieceBatch (newPiece key parents edges))) ∧
  (∀ {child : OnlineProgram} {entry bits floor limit maxBirth allocation : ℕ} {η : ℝ}
    {regs : List (Bool × ℕ)} {before after : List PieceBatch} {s t rootBuffer : ArithmeticState}
    {old : SchedulerLiveLedger regs before s} {next : SchedulerLiveLedger regs after t} {b : PieceBatch}
    (stable : BernsteinSamplerInput child entry bits floor limit maxBirth η old b)
    (arena : BernsteinSamplerArena floor rootBuffer old)
    (prior : b ∈ before) (member : b ∈ after)
    (slot : next.slot b.start.key = old.slot b.start.key) (paused : next.paused b.start.key = old.paused b.start.key)
    (width : s.nr 2 = bits) (descriptor : s.nr 57 = 8*2^bits) (sameFloor : t.nr 56 = s.nr 56)
    (fits : s.nr 59 < 2^bits) (space : s.nr 58 ≤ s.nr 56) (base : 18*2^bits ≤ s.nr 58)
    (rootAbove : 18*2^bits ≤ rootBuffer.nr 17) (packed : 3*(limit*maxBirth+1) < 8*2^bits)
    (frame : SchedulerPrivateArrays (3*(limit*maxBirth+1)) (s.nr 58) (s.nr 59) s t allocation),
    BernsteinSamplerInput child entry bits floor limit maxBirth η next b ∧
      ∀ j, 17 ≤ j → j ≤ 24 → (next.buffers b.start.key).nr j = (old.buffers b.start.key).nr j)) ∧
  ((∀ {buffer s t : ArithmeticState}
    (frame : SchedulerAdministrativeFrame s t)
    (descriptorAbove : 3*s.nm 0 < metadataHead (atContext s 1))
    (descriptorBelow : metadataHead (atContext s 1)+9 ≤ s.nr 56)
    (inputAbove : ∀ j, 17 ≤ j → j ≤ 20 → 3*s.nm 0 < buffer.nr j)
    (inputBelow : ∀ j, 17 ≤ j → j ≤ 20 → buffer.nr j+buffer.nr (j+4) ≤ s.nr 56),
    BernsteinRootBufferFrame buffer s t) ∧
  (∀ {buffer s t : ArithmeticState} {bits lo hi slot allocation : ℕ}
    (frame : SchedulerPrivateArrays lo hi slot s t allocation) (floor : t.nr 56 = s.nr 56)
    (offset : s.nr 56 = 32*2^bits) (metadata : s.nr 57 = 8*2^bits)
    (packed : lo < 8*2^bits) (sampler : 2 ≤ slot) (slotFits : slot < 2^bits)
    (high : 18*2^bits ≤ hi)
    (rootInput : ∀ j, 17 ≤ j → j ≤ 20 → 18*2^bits ≤ buffer.nr j)
    (rootEnd : ∀ j, 17 ≤ j → j ≤ 20 → buffer.nr j+buffer.nr (j+4) ≤ min hi (s.nr 56)),
    BernsteinRootBufferFrame buffer s t) ∧
  (∀ {bits : ℕ} {first : Bool} {s t : ArithmeticState}
    (prior : BernsteinReplayRegisters bits first s) (frame : SchedulerAdministrativeFrame s t),
    BernsteinReplayRegisters bits first t) ∧
  (∀ {bits lo hi slot allocation : ℕ} {first : Bool} {s t : ArithmeticState}
    (prior : BernsteinReplayRegisters bits first s) (frame : SchedulerPrivateArrays lo hi slot s t allocation)
    (offset : t.nr 56 = s.nr 56),
    BernsteinReplayRegisters bits first t) ∧
  (∀ {bits : ℕ} {first : Bool} {η : ℝ} {s t : ArithmeticState}
    (prior : BernsteinReplayParameters bits first η s) (packed : 3*s.nm 0 < 8*2^bits)
    (frame : SchedulerAdministrativeFrame s t),
    BernsteinReplayParameters bits first η t) ∧
  (∀ {bits lo hi slot allocation : ℕ} {first : Bool} {η : ℝ} {s t : ArithmeticState}
    (prior : BernsteinReplayParameters bits first η s) (packed : lo < 8*2^bits)
    (input : 18*2^bits ≤ hi) (selected : 2 ≤ slot)
    (frame : SchedulerPrivateArrays lo hi slot s t allocation) (floor : t.nr 56 = s.nr 56),
    BernsteinReplayParameters bits first η t) ∧
  (∀ {decomposer : OnlineProgram} {entry : ℕ} {regs : List (Bool × ℕ)} {n m bits : ℕ}
    {φ η : ℝ} {G : Graph} {origin s t root : ArithmeticState} {first : Bool}
    (saved : BernsteinRootBuffers decomposer entry regs n m φ G origin root)
    (prior : BernsteinRootBufferFrame saved.buffer origin s)
    (parameters : BernsteinReplayParameters bits first η s)
    (inputAbove : ∀ j, 17 ≤ j → j ≤ 20 → 18*2^bits ≤ saved.buffer.nr j)
    (packed : 3*s.nm 0 < 8*2^bits) (frame : SchedulerAdministrativeFrame s t),
    BernsteinReplayParameters bits first η t ∧ BernsteinRootBufferFrame saved.buffer origin t) ∧
  (∀ {decomposer : OnlineProgram} {entry : ℕ} {regs : List (Bool × ℕ)} {n m bits lo hi slot allocation : ℕ}
    {φ η : ℝ} {G : Graph} {origin s t root : ArithmeticState} {first : Bool}
    (saved : BernsteinRootBuffers decomposer entry regs n m φ G origin root)
    (prior : BernsteinRootBufferFrame saved.buffer origin s)
    (parameters : BernsteinReplayParameters bits first η s)
    (inputAbove : ∀ j, 17 ≤ j → j ≤ 20 → 18*2^bits ≤ saved.buffer.nr j)
    (inputBelow : ∀ j, 17 ≤ j → j ≤ 20 → saved.buffer.nr j+saved.buffer.nr (j+4) ≤ hi)
    (base : 18*2^bits ≤ hi) (packed : lo < 8*2^bits)
    (child : 2 ≤ slot) (fits : slot < 2^bits)
    (frame : SchedulerPrivateArrays lo hi slot s t allocation) (floor : t.nr 56 = s.nr 56),
    BernsteinReplayParameters bits first η t ∧ BernsteinRootBufferFrame saved.buffer origin t) ∧
  (∀ (step : InteractionState → InteractionState) (s : InteractionState) (ticks : ℕ)
    (check : ∀ i < ticks, ((step^[i]) s).machine.nr 59 ≤ ((step^[i+1]) s).machine.nr 59),
    ∀ lo hi, lo ≤ hi → hi ≤ ticks →
      ((step^[lo]) s).machine.nr 59 ≤ ((step^[hi]) s).machine.nr 59) ∧
  (∀ {β : PieceEdit → Prop} (pieces : List PieceBatch)
    (activate : ∀ key parents edges, .create key parents edges ∈ initialSamplerEdits pieces →
      β (.create key parents edges)),
    ∀ edit ∈ initialSamplerEdits pieces, β edit) ∧
  (∀ {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (P scanPre scanPost replayPre replayPost retirePre retirePost : OnlineProgram)
    (gate erase birth childPC bits floor slots limit n m T strength maxBirth activationRate : ℕ)
    (regs : List (Bool × ℕ)) (ε η : ℝ) (B : ResourceBounds) (G rows : Graph)
    (S : Strategy) (ω : BucketTape) (pieces : List PieceBatch) (s : InteractionState)
    (tapes : Fin (slots+1) → BucketTape) (origin : ArithmeticState)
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
    (rootFits : 1 < 2^bits)
    (decoded : decodeEdits rows.length rows = some (initialSamplerEdits pieces))
    (valid : applyPieceEdits [] (initialSamplerEdits pieces) =
      some (((initialSamplerEdits pieces).foldl advancePieceBatches []).map PieceBatch.checkpoint))
    (ready : SchedulerPassInvariant regs scanPre.length childPC bits 1 floor rows
      ⟨frameRecordCount (initialSamplerEdits pieces),fun _ => 0,[]⟩ (initialSamplerEdits pieces) s)
    (archive : BernsteinSamplerArchive strength maxBirth slots B η ready.pieces tapes authority)
    (memory : BernsteinReplayMemory true limit origin s.machine)
    (allocation : s.machine.nr 59+(initialSamplerEdits pieces).countP PieceEdit.creates ≤ limit)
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
    (arenaFloor : floor = 32*2^bits) (packed : 3*(limit*maxBirth+1) < 8*2^bits)
    (arenaRegisters : ∀ q unread, Keep q unread → q.machine.nr 57 = 8*2^bits ∧ q.machine.nr 41 = 8*2^bits)
    (activateBirth : ∀ scan key parents edges rest q unread
      (state : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows scan
        (.create key parents edges::rest) q),
      .create key parents edges ∈ initialSamplerEdits pieces →
      BernsteinReplayEdits scan (.create key parents edges::rest)
        ((initialSamplerEdits pieces).foldl advancePieceBatches []) →
      BernsteinSamplerArchive strength maxBirth slots B η state.pieces unread authority →
      BernsteinReplayMemory true limit origin q.machine → Keep q unread → Observe q state.pieces unread →
      q.machine.nr 59+(.create key parents edges::rest).countP PieceEdit.creates ≤ limit →
      .remove key ∉ rest →
      ∀ records : ℕ,
      records+pieceEditRecords (.create key parents edges) ≤ frameRecordCount (initialSamplerEdits pieces) →
      q.machine.nr 58 ≤ s.machine.nr 58+4*records →
      ∃ ticks, let advanced := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)
        ∃ next : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows
            (advanceFrameReplay scan (.create key parents edges)) rest advanced.1,
          BernsteinSamplerArchive strength maxBirth slots B η next.pieces advanced.2 authority ∧
          BernsteinReplayMemory true limit origin advanced.1.machine ∧
          advanced.1.outputs = q.outputs ∧ advanced.1.G = q.G ∧ advanced.1.work = q.work+ticks ∧
          advanced.1.machine.nr 59 = q.machine.nr 59+1 ∧
          ticks ≤ activationRate*pieceEditRecords (.create key parents edges) ∧ Keep advanced.1 advanced.2 ∧
          advanced.1.machine.nr 58 ≤ s.machine.nr 58+4*(records+pieceEditRecords (.create key parents edges)) ∧
          Observe advanced.1 next.pieces advanced.2),
    ∃ ticks, let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,tapes)
      ∃ finished : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows
          ⟨0,fun _ => 0,(initialSamplerEdits pieces).foldl advancePieceBatches []⟩ [] t.1,
        BernsteinSamplerArchive strength maxBirth slots B η finished.pieces t.2 authority ∧
        BernsteinReplayMemory true limit origin t.1.machine ∧ t.1.outputs = s.outputs ∧ t.1.G = s.G ∧
        t.1.machine.nr 59 ≤ s.machine.nr 59+(initialSamplerEdits pieces).countP PieceEdit.creates ∧
        Keep t.1 t.2 ∧ ∃ administrative active,
          t.1.work = s.work+administrative+active ∧
          administrative ≤ (28*bits+158)*(initialSamplerEdits pieces).length+
            (8*bits+75)*ready.pieces.retirementRows (initialSamplerEdits pieces)+(8*bits+25) ∧
          active ≤ activationRate*frameRecordCount (initialSamplerEdits pieces) ∧
          t.1.machine.nr 58 ≤ s.machine.nr 58+4*frameRecordCount (initialSamplerEdits pieces) ∧ Observe t.1 finished.pieces t.2) ∧
  (∀ {P decomposer : OnlineProgram} {rootEntry : ℕ} {regs : List (Bool × ℕ)}
    {slots pieceEntry n m T bits ticks : ℕ} {first : Bool} {ε φ η : ℝ} {G : Graph} {S : Strategy}
    {full unread : Fin (slots+1) → BucketTape} {origin root : ArithmeticState}
    {s : InteractionState} {ω : BucketTape}
    (before : Bernstein59ParkedAt P decomposer rootEntry regs slots pieceEntry n m T bits
      first ε φ η G S full origin root s unread)
    (packed : 3*s.machine.nm 0 < 8*2^bits),
    let step := onlineStep P n m 0 T ε G false S ω
    let next := step^[ticks] s
    next.history.2.2 = s.history.2.2 →
    SchedulerAdministrativeFrame s.machine next.machine →
    (∀ i < ticks, let q := step^[i] s
      q.machine.pc = pieceEntry → q.machine.nr 1 < next.machine.nr 59) →
    Bernstein59ParkedAt P decomposer rootEntry regs slots pieceEntry n m T bits
      first ε φ η G S full origin root next unread) ∧
  (∀ {P decomposer : OnlineProgram} {rootEntry : ℕ} {regs : List (Bool × ℕ)}
    {slots pieceEntry n m T bits : ℕ} {first : Bool} {ε φ η : ℝ} {G : Graph} {S : Strategy}
    {full unread : Fin (slots+1) → BucketTape} {origin root : ArithmeticState}
    {s : InteractionState}
    (saved : Bernstein59ParkedAt P decomposer rootEntry regs slots pieceEntry n m T bits
      first ε φ η G S full origin root s unread),
    s.machine.nr 57 = 8*2^bits ∧ s.machine.nr 41 = 8*2^bits) ∧
  (∀ {P decomposer : OnlineProgram} {rootEntry : ℕ} {regs : List (Bool × ℕ)}
    {slots pieceEntry n m T bits lower upper slot allocation : ℕ} {first : Bool} {ε φ η : ℝ}
    {G : Graph} {S : Strategy} {full unread after : Fin (slots+1) → BucketTape}
    {origin root : ArithmeticState} {s t : InteractionState} {time : ℕ}
    (before : BernsteinParkedReplay P decomposer rootEntry regs slots pieceEntry n m T bits first
      ε φ η G S full origin root time s unread)
    (reach : ∃ nextTime, BernsteinReplayReach P slots pieceEntry n m T ε G S full nextTime t after)
    (cutoff : upper = s.machine.nr 58) (packed : lower < 8*2^bits)
    (child : 2 ≤ slot) (fits : slot < 2^bits)
    (frame : SchedulerPrivateArrays lower upper slot s.machine t.machine allocation)
    (sameFloor : t.machine.nr 56 = s.machine.nr 56),
    Bernstein59ParkedAt P decomposer rootEntry regs slots pieceEntry n m T bits first
      ε φ η G S full origin root t after) ∧
  (∀ {P decomposer : OnlineProgram} {rootEntry : ℕ} {regs : List (Bool × ℕ)}
    {slots pieceEntry n m T bits lower upper slot : ℕ} {first : Bool} {ε φ η : ℝ}
    {G : Graph} {S : Strategy} {full unread after : Fin (slots+1) → BucketTape}
    {origin root : ArithmeticState} {s t : InteractionState} {time : ℕ}
    (before : BernsteinParkedReplay P decomposer rootEntry regs slots pieceEntry n m T bits first
      ε φ η G S full origin root time s unread)
    (reach : ∃ nextTime, BernsteinReplayReach P slots pieceEntry n m T ε G S full nextTime t after)
    (below : ∀ j, 17 ≤ j → j ≤ 20 → before.saved.buffer.nr j+before.saved.buffer.nr (j+4) ≤ upper)
    (base : 18*2^bits ≤ upper) (packed : lower < 8*2^bits) (child : 2 ≤ slot) (fits : slot < 2^bits)
    (frame : SchedulerPrivateArrays lower upper slot s.machine t.machine)
    (sameFloor : t.machine.nr 56 = s.machine.nr 56),
    Bernstein59ParkedAt P decomposer rootEntry regs slots pieceEntry n m T bits first
      ε φ η G S full origin root t after) ∧
  (∀ {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    {P decomposer : OnlineProgram} {rootEntry : ℕ} {regs : List (Bool × ℕ)}
    {replayEntry pieceEntry childPC bits floor slots limit n m T strength maxBirth activationRate : ℕ}
    {ε C φ A : ℝ} {B : ResourceBounds} {G rows : Graph} {S : Strategy}
    {full tapes : Fin (slots+1) → BucketTape} {origin root : ArithmeticState}
    {s : InteractionState} {arrival : ℕ} {pieces : List PieceBatch}
    (permanent : Fin (slots+1))
    (Observe : ∀ (q : InteractionState) {children : List PieceBatch},
      SchedulerLiveLedger regs children q.machine → (Fin (slots+1) → BucketTape) → Prop)
    (initialTime : BernsteinCheckpointTime P slots n m T ε G S full arrival (s,tapes))
    (initialEmpty : s.outputs = [])
    (inputValid : ValidGraph n s.G) (inputCapacity : s.G.length ≤ m) (unit : UnweightedInput s.G)
    (related : List.Forall₂ SamplerMatchesPiece pieces
      ((initialSamplerEdits pieces).foldl advancePieceBatches []))
    (decomposition : ValidDecomposition C φ n m s.G (pieces.map PieceBatch.checkpoint))
    (packed : 3*(limit*maxBirth+1) < 8*2^bits)
    (uniform : ∀ labels cap, cap ≤ maxBirth → sizeBudget B labels cap (ε*φ^5/(2*C^2)) ≤ A*labels)
    (replayed :
      ∃ ticks, let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,tapes)
        ∃ cursor : SchedulerPassInvariant regs replayEntry childPC bits 1 floor rows
            ⟨0,fun _ => 0,(initialSamplerEdits pieces).foldl advancePieceBatches []⟩ [] t.1,
          BernsteinSamplerArchive strength maxBirth slots B (ε*φ^5/(2*C^2)) cursor.pieces t.2 authority ∧
          BernsteinReplayMemory true limit origin t.1.machine ∧ t.1.outputs = s.outputs ∧ t.1.G = s.G ∧
          t.1.machine.nr 59 ≤ s.machine.nr 59+(initialSamplerEdits pieces).countP PieceEdit.creates ∧
          Bernstein59ParkedAt P decomposer rootEntry regs slots pieceEntry n m T bits
            true ε φ (ε*φ^5/(2*C^2)) G S full origin root t.1 t.2 ∧
          t.2 permanent = tapes permanent ∧
          ∃ admin active, t.1.work = s.work+admin+active ∧
            admin ≤ (28*bits+158)*(initialSamplerEdits pieces).length+(8*bits+25) ∧
            active ≤ activationRate*frameRecordCount (initialSamplerEdits pieces) ∧
            t.1.machine.nr 58 ≤ s.machine.nr 58+4*frameRecordCount (initialSamplerEdits pieces) ∧ Observe t.1 cursor.pieces t.2),
    ∃ ticks, let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,tapes)
      ∃ exit : BernsteinReplayExit replayEntry regs C φ ε A B bits floor slots n m maxBirth strength childPC t.1 t.2 authority,
        exit.root = root ∧ exit.pieces = pieces ∧ exit.samplers = (initialSamplerEdits pieces).foldl advancePieceBatches [] ∧
        BernsteinCheckpointTime P slots n m T ε G S full (ticks+arrival) t ∧ t.1.outputs = [] ∧
        t.1.G = s.G ∧ t.1.machine.nr 59 ≤ s.machine.nr 59+(initialSamplerEdits pieces).countP PieceEdit.creates ∧
        Bernstein59ParkedAt P decomposer rootEntry regs slots pieceEntry n m T bits
          true ε φ (ε*φ^5/(2*C^2)) G S full origin root t.1 t.2 ∧
        t.2 permanent = tapes permanent ∧
        Observe t.1 exit.cursor.pieces t.2 ∧
        BernsteinReplayMemory true limit origin t.1.machine ∧
        t.1.machine.nr 58 ≤ s.machine.nr 58+4*frameRecordCount (initialSamplerEdits pieces) ∧
        t.1.work ≤ s.work+(28*bits+158)*(initialSamplerEdits pieces).length+
          (8*bits+25)+activationRate*frameRecordCount (initialSamplerEdits pieces)) ∧
  (∀ {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    {P decomposer : OnlineProgram} {rootEntry : ℕ} {regs : List (Bool × ℕ)}
    {replayEntry pieceEntry childPC bits floor slots limit n m T strength maxBirth birthRate eraseRate : ℕ}
    {ε C φ A : ℝ} {B : ResourceBounds} {G rows : Graph} {S : Strategy}
    {full tapes : Fin (slots+1) → BucketTape} {origin root : ArithmeticState}
    {s : InteractionState} {arrival baseRecords baseWork inputBase scanBudget : ℕ}
    {pieces batches : List PieceBatch} {edits : List PieceEdit}
    (permanent : Fin (slots+1))
    (Observe : ∀ (q : InteractionState) {children : List PieceBatch},
      SchedulerLiveLedger regs children q.machine → (Fin (slots+1) → BucketTape) → Prop)
    (Lifetime : ∀ {children : List PieceBatch} {q : ArithmeticState},
      SchedulerLiveLedger regs children q → List ChildWorkAccount → Prop)
    (time : BernsteinCheckpointTime P slots n m T ε G S full arrival (s,tapes))
    (valid : ValidGraph n s.G) (cap : s.G.length ≤ m) (unit : UnweightedInput s.G)
    (related : List.Forall₂ SamplerMatchesPiece pieces (edits.foldl advancePieceBatches batches))
    (decomposition : ValidDecomposition C φ n m s.G (pieces.map PieceBatch.checkpoint))
    (packed : 3*(limit*maxBirth+1) < 8*2^bits)
    (uniform : ∀ labels cap, cap ≤ maxBirth → sizeBudget B labels cap (ε*φ^5/(2*C^2)) ≤ A*labels)
    (replayed :
      ∃ ticks, let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,tapes)
        ∃ cursor : SchedulerPassInvariant regs replayEntry childPC bits 1 floor rows
            ⟨0,fun _ => 0,edits.foldl advancePieceBatches batches⟩ [] t.1,
          BernsteinSamplerArchive strength maxBirth slots B (ε*φ^5/(2*C^2)) cursor.pieces t.2 authority ∧
          BernsteinReplayMemory false limit origin t.1.machine ∧ t.1.outputs = s.outputs ∧ t.1.G = s.G ∧
          t.1.machine.nr 59 ≤ s.machine.nr 59+edits.countP PieceEdit.creates ∧
          Bernstein59ParkedAt P decomposer rootEntry regs slots pieceEntry n m T bits
            false ε φ (ε*φ^5/(2*C^2)) G S full origin root t.1 t.2 ∧
          t.2 permanent = tapes permanent ∧
          ∃ admin active, t.1.work = s.work+admin+active ∧
            admin ≤ scanBudget ∧
            (∃ account : BernsteinReplayAccount birthRate eraseRate baseRecords baseWork inputBase
              (frameRecordCount edits) active t.1.machine, Lifetime cursor.pieces account.charge.charge.accounts) ∧
            Observe t.1 cursor.pieces t.2),
    ∃ ticks, let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,tapes)
      ∃ exit : BernsteinReplayExit replayEntry regs C φ ε A B bits floor slots n m maxBirth strength childPC t.1 t.2 authority,
        exit.root = root ∧ exit.pieces = pieces ∧
        BernsteinCheckpointTime P slots n m T ε G S full (ticks+arrival) t ∧
        t.1.outputs = s.outputs ∧ t.1.G = s.G ∧ t.1.machine.nr 63 = 2 ∧
        t.1.machine.nr 59 ≤ s.machine.nr 59+edits.countP PieceEdit.creates ∧
        Bernstein59ParkedAt P decomposer rootEntry regs slots pieceEntry n m T bits
          false ε φ (ε*φ^5/(2*C^2)) G S full origin root t.1 t.2 ∧
        t.2 permanent = tapes permanent ∧
        BernsteinReplayMemory false limit origin t.1.machine ∧
        ∃ admin active, t.1.work = s.work+admin+active ∧
          admin ≤ scanBudget ∧
          (∃ account : BernsteinReplayAccount birthRate eraseRate baseRecords baseWork inputBase
            (frameRecordCount edits) active t.1.machine, Lifetime exit.cursor.pieces account.charge.charge.accounts) ∧
          Observe t.1 exit.cursor.pieces t.2) ∧
  (∀ {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (P decomposer scanPre scanPost replayPre replayPost retirePre retirePost : OnlineProgram)
    (regs : List (Bool × ℕ))
    (rootEntry pieceEntry gate erase birth childPC bits floor slots limit n m T strength maxBirth activationRate : ℕ)
    (ε C φ A : ℝ) (B : ResourceBounds) (G rows : Graph) (S : Strategy) (ω : BucketTape)
    (pieces : List PieceBatch) (s : InteractionState) (full tapes : Fin (slots+1) → BucketTape)
    (origin root : ArithmeticState) (arrival : ℕ)
    (permanent : Fin (slots+1))
    (layoutScan : P = scanPre++(schedulerFramePrepassCode scanPre.length retirePre.length replayPre.length).map .core++scanPost)
    (layoutRetire : P = retirePre++schedulerRetireCode retirePre.length scanPre.length++retirePost)
    (layoutReplay : P = replayPre++(schedulerFrameReplayCode replayPre.length gate erase birth).map .core++replayPost)
    (scanAbove : pieceEntry+1 ≤ scanPre.length) (retireAbove : pieceEntry+1 ≤ retirePre.length)
    (replayAbove : pieceEntry+1 ≤ replayPre.length)
    («protected» : List ℕ)
    (protection : BernsteinCoordinatorProtection «protected»
      scanPre.length (schedulerFramePrepassCode scanPre.length retirePre.length replayPre.length).length
      retirePre.length (schedulerRetireCode retirePre.length scanPre.length).length
      replayPre.length (schedulerFrameReplayCode replayPre.length gate erase birth).length)
    (rootFits : 1 < 2^bits)
    (decoded : decodeEdits rows.length rows = some (initialSamplerEdits pieces))
    (valid : applyPieceEdits [] (initialSamplerEdits pieces) =
      some (((initialSamplerEdits pieces).foldl advancePieceBatches []).map PieceBatch.checkpoint))
    (ready : SchedulerPassInvariant regs scanPre.length childPC bits 1 floor rows
      ⟨frameRecordCount (initialSamplerEdits pieces),fun _ => 0,[]⟩ (initialSamplerEdits pieces) s)
    (archive : BernsteinSamplerArchive strength maxBirth slots B (ε*φ^5/(2*C^2)) ready.pieces tapes authority)
    (memory : BernsteinReplayMemory true limit origin s.machine)
    (available : s.machine.nr 59+(initialSamplerEdits pieces).countP PieceEdit.creates ≤ limit)
    (time : BernsteinCheckpointTime P slots n m T ε G S full arrival (s,tapes))
    (inputValid : ValidGraph n s.G) (inputCap : s.G.length ≤ m) (unit : UnweightedInput s.G)
    (empty : s.outputs = [])
    (related : List.Forall₂ SamplerMatchesPiece pieces ((initialSamplerEdits pieces).foldl advancePieceBatches []))
    (decomposition : ValidDecomposition C φ n m s.G (pieces.map PieceBatch.checkpoint))
    (noRetire : ready.pieces.retirementRows (initialSamplerEdits pieces) = 0)
    (arenaFloor : floor = 32*2^bits) (packed : 3*(limit*maxBirth+1) < 8*2^bits)
    (uniform : ∀ labels cap, cap ≤ maxBirth → sizeBudget B labels cap (ε*φ^5/(2*C^2)) ≤ A*labels)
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
        pieceEntry+1 ≤ pc ∧ pc ∉ «protected») →
      Observe t next unread),
    let η := ε*φ^5/(2*C^2)
    let Keep q view :=
      Bernstein59ParkedAt P decomposer rootEntry regs slots pieceEntry n m T bits true ε φ η G S full origin root q view ∧
      view permanent = tapes permanent
    Keep s tapes →
    (∀ scan key parents edges rest q unread
      (state : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows scan
        (.create key parents edges::rest) q),
      .create key parents edges ∈ initialSamplerEdits pieces →
      BernsteinReplayEdits scan (.create key parents edges::rest)
        ((initialSamplerEdits pieces).foldl advancePieceBatches []) →
      BernsteinSamplerArchive strength maxBirth slots B η state.pieces unread authority →
      BernsteinReplayMemory true limit origin q.machine → Keep q unread → Observe q state.pieces unread →
      q.machine.nr 59+(.create key parents edges::rest).countP PieceEdit.creates ≤ limit →
      .remove key ∉ rest →
      ∀ records : ℕ,
      records+pieceEditRecords (.create key parents edges) ≤ frameRecordCount (initialSamplerEdits pieces) →
      q.machine.nr 58 ≤ s.machine.nr 58+4*records →
      ∃ ticks, let advance := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)
        ∃ next : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows
            (advanceFrameReplay scan (.create key parents edges)) rest advance.1,
          BernsteinSamplerArchive strength maxBirth slots B η next.pieces advance.2 authority ∧
          BernsteinReplayMemory true limit origin advance.1.machine ∧
          advance.1.outputs = q.outputs ∧ advance.1.G = q.G ∧ advance.1.work = q.work+ticks ∧
          advance.1.machine.nr 59 = q.machine.nr 59+1 ∧
          ticks ≤ activationRate*pieceEditRecords (.create key parents edges) ∧ Keep advance.1 advance.2 ∧
          advance.1.machine.nr 58 ≤ s.machine.nr 58+4*(records+pieceEditRecords (.create key parents edges)) ∧
          Observe advance.1 next.pieces advance.2) →
    ∃ ticks, let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,tapes)
      ∃ exit : BernsteinReplayExit replayPre.length regs C φ ε A B bits floor slots n m maxBirth strength childPC t.1 t.2 authority,
        exit.root = root ∧ exit.pieces = pieces ∧ exit.samplers = (initialSamplerEdits pieces).foldl advancePieceBatches [] ∧
        BernsteinCheckpointTime P slots n m T ε G S full (ticks+arrival) t ∧
        t.1.outputs = [] ∧ t.1.G = s.G ∧
        t.1.machine.nr 59 ≤ s.machine.nr 59+(initialSamplerEdits pieces).countP PieceEdit.creates ∧
        Keep t.1 t.2 ∧
        Observe t.1 exit.cursor.pieces t.2 ∧
        BernsteinReplayMemory true limit origin t.1.machine ∧
        t.1.machine.nr 58 ≤ s.machine.nr 58+4*frameRecordCount (initialSamplerEdits pieces) ∧
        t.1.work ≤ s.work+(28*bits+158)*(initialSamplerEdits pieces).length+
          (8*bits+25)+activationRate*frameRecordCount (initialSamplerEdits pieces)) ∧
  (∀ {P replayPre replayPost gatePre gatePost restorePre restorePost publishPre publishPost decomposer : OnlineProgram}
    {regs : List (Bool × ℕ)} {erase birth bits floor slots n m T maxBirth strength childPC entry resume limit : ℕ}
    {rootRate adminRate birthRate eraseRate elapsed : ℕ}
    {ε C φ A : ℝ} {B samplerBounds : ResourceBounds} {G : Graph} {S strategy : Strategy} {tape : BucketTape}
    {s root : InteractionState} {full tapes : Fin (slots+1) → BucketTape} {origin : ArithmeticState}
    {authority : Option (ℕ → Strategy → BucketTape → Prop)} {nativeFirst : Snapshot}
    (ω : BucketTape)
    (replay : P = replayPre++(schedulerFrameReplayCode replayPre.length gatePre.length erase birth).map .core++replayPost)
    (gate : P = gatePre++[.core (.natConst 8 1),.core (.natBranch 63 8 restorePre.length publishPre.length)]++gatePost)
    (restore : P = restorePre++(schedulerInitialRestoreCode restorePre.length publishPre.length).map .core++restorePost)
    (publish : P = publishPre++schedulerPublishCode publishPre.length resume regs++publishPost)
    (ready : BernsteinReplayExit replayPre.length regs C φ ε A samplerBounds bits floor slots n m maxBirth strength childPC s tapes authority)
    (memory : BernsteinReplayMemory true limit origin s.machine)
    (sourceYield : BernsteinSourceYield decomposer n m T φ G strategy tape root)
    (rootMatches : ready.root = root.machine) (graphMatches : root.G = s.G)
    (rootOutput : root.outputs = [nativeFirst]) (unit : UnweightedInput G) (empty : s.outputs = [])
    (allocated : s.machine.nr 59 ≤ 2+nativeFirst.H.length)
    (source : BernsteinSourceContinuation decomposer n m T C φ G strategy tape root ready.pieces)
    (nonnegative : 0 ≤ ε*φ^5/(2*C^2))
    (beforeRoot : BernsteinRootBuffers decomposer entry regs n m φ G origin root.machine)
    (rootFrame : BernsteinRootBufferFrame beforeRoot.buffer origin s.machine)
    (metadata : metadataHead (atContext origin 1)+9 ≤ origin.nr 56)
    (position : BernsteinCheckpointTime P slots n m T ε G S full elapsed (s,tapes))
    (budget : ((s.work+bernsteinReplayExitTicks s.machine+1 : ℕ) : ℝ) ≤ initBudget B n m ε),
    let step := bernsteinRoutedStep slots P n m T ε G S
    let ticks := bernsteinReplayExitTicks s.machine
    let before := step^[ticks] (s,tapes)
    let out := step before
    let frame := publicationSnapshot before.1
    out.1.outputs = [frame] ∧ (frame.work : ℝ) ≤ initBudget B n m ε ∧
      BernsteinCheckpointTime P slots n m T ε G S full (ticks+elapsed+1) out ∧
      (∃ current : BernsteinPublicCheckpoint P decomposer entry regs C φ ε samplerBounds slots n m T maxBirth strength limit
        rootRate adminRate birthRate eraseRate G S strategy tape full frame frame out.1 out.2 authority,
        current.publication.root = root ∧ current.publication.rootBuffers.buffer.nr = beforeRoot.buffer.nr ∧
        BernsteinLedgerPublicationMatch ready.cursor.pieces current.publication.ledger ∧
        current.charge.accounts = List.replicate (out.1.machine.nr 59-2) ⟨0,0,0,0⟩) ∧
      out.1.machine.nr 59 = s.machine.nr 59 ∧ SchedulerRootRestoreFrame s.machine out.1.machine)) := by sorry

end AdaptiveRefresh.Main.Reduction
