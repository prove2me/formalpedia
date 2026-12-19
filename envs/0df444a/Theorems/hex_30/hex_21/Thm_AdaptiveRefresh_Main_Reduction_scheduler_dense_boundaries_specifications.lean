-- Prove2me | Theorems.hex_30.hex_21.Thm_AdaptiveRefresh_Main_Reduction_scheduler_dense_boundaries_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_dense_boundaries_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-17T00:00:56.927839+00:00
-- url     : https://prove2.me/theorems/3021e6d0-126c-53f0-91fc-ab289ae77cbe
-- title:
--   Certified replay and publication boundaries imply the dense scheduler
-- statement:
--   Initial report preparation and certified replay preserve the required state. The first and later publication boundaries then give the dense guarantee in Lemma 5.9.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_7c.hex_d3.Def_AdaptiveRefresh_Main_Reduction_SchedulerDenseBoundariesBatch

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false

open VehicleRoutingSurvey.Routing
open private destination from Definitions.hex_9f.hex_e8.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildContexts
open private writtenRegister from Definitions.hex_d9.hex_1d.Def_AdaptiveRefresh_Main_Reduction_ChildCompiler
open private registerStorePrelude from Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters
open private frameAddressSetup from Definitions.hex_1f.hex_6f.Def_AdaptiveRefresh_Main_Reduction_SchedulerEditDispatch
open private frameStrideSetup from Definitions.hex_1f.hex_6f.Def_AdaptiveRefresh_Main_Reduction_SchedulerEditDispatch
open private frameCursorFinish from Definitions.hex_1f.hex_6f.Def_AdaptiveRefresh_Main_Reduction_SchedulerEditDispatch
open private contextAccess from Definitions.hex_da.hex_64.Def_AdaptiveRefresh_Main_Reduction_SchedulerMemory
open private metadataTransfers from Definitions.hex_5e.hex_f8.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildMetadata
open private eraseFromPiece from Definitions.hex_94.hex_20.Def_AdaptiveRefresh_Main_Reduction_PieceBatches
open MeasureTheory
open scoped ENNReal
open private capacityLogFactor from Definitions.hex_e1.hex_47.Def_AdaptiveRefresh_Main_Reduction_SchedulerParameters
open private additiveScaleConstant from Definitions.hex_e1.hex_47.Def_AdaptiveRefresh_Main_Reduction_SchedulerParameters
open private publicationSnapshot from Definitions.hex_ab.hex_84.Def_AdaptiveRefresh_Main_Reduction_SchedulerCheckpointBatch

namespace AdaptiveRefresh.Main.Reduction

theorem scheduler_dense_boundaries_specifications :
  ((∀ {buffer s t : ArithmeticState}
    (floor : t.nr 56 = s.nr 56) (metadata : t.nr 57 = s.nr 57)
    (unchanged : ∀ i,
      (metadataHead (atContext s 1) ≤ i ∧ i < metadataHead (atContext s 1)+9) ∨
        (∃ j, 17 ≤ j ∧ j ≤ 20 ∧ buffer.nr j ≤ i ∧ i < buffer.nr j+buffer.nr (j+4)) →
      t.nm i = s.nm i ∧ t.rm i = s.rm i),
    BernsteinRootBufferFrame buffer s t) ∧
  (∀ {P : OnlineProgram} {n m T ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {ω : BucketTape} {q : InteractionState}
    (scope : ∀ i < ticks,
      ∃ op : ArithmeticInstruction,
        P[((onlineStep P n m 0 T ε G false S ω)^[i] q).machine.pc]? = some (.core op) ∧
        destination (.core op) ≠ some (false,1)),
    ∀ i ≤ ticks, ((onlineStep P n m 0 T ε G false S ω)^[i] q).machine.nr 1 = q.machine.nr 1) ∧
  (∀ {P : OnlineProgram} {base n m T ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {ω : BucketTape} {s : InteractionState}
    (scope : ∀ i < ticks,
      let q := (onlineStep P n m 0 T ε G false S ω)^[i] s
      ∃ op : ArithmeticInstruction, P[q.machine.pc]? = some (.core op) ∧ base ≤ q.machine.pc ∧
        SchedulerTargetsAtLeast (base+1) (.core op))
    (running : ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).done = false)
    (live : ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).machine.halted = false),
    ∀ i, 0 < i → i ≤ ticks → base < ((onlineStep P n m 0 T ε G false S ω)^[i] s).machine.pc) ∧
  (∀ (base dispatch : ℕ) (regs : List (Bool × ℕ)),
    ∀ inst ∈ schedulerDecompositionCallback base dispatch regs, ∃ op : ArithmeticInstruction,
      inst = .core op ∧ destination (.core op) ≠ some (false,1)) ∧
  (∀ {P pre post : OnlineProgram} {targets : List ℕ} {n m T ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {ω : BucketTape} {s : InteractionState}
    (layout : P = pre++(resumeDispatchCode pre.length targets).map OnlineInstruction.core++post)
    (inside : ∀ i < ticks,
      let pc := ((onlineStep P n m 0 T ε G false S ω)^[i] s).machine.pc
      pre.length ≤ pc ∧ pc < pre.length+(resumeDispatchCode pre.length targets).length),
    ∀ i ≤ ticks, ((onlineStep P n m 0 T ε G false S ω)^[i] s).machine.nr 1 = s.machine.nr 1) ∧
  (∀ (P callbackPre callbackPost gatePre gatePost normalizePre normalizePost : OnlineProgram)
    (regs : List (Bool × ℕ)) (replay childPC bits floor slots n m T : ℕ)
    (ε : ℝ) (G rows : Graph) (S : Strategy) (ω : BucketTape)
    (s : InteractionState) (tapes : Fin (slots+1) → BucketTape)
    (edits : List PieceEdit) (final : List ExpanderPiece)
    (callback : P = callbackPre++schedulerDecompositionCallback callbackPre.length gatePre.length regs++callbackPost)
    (gate : P = gatePre++[.core (.natConst 8 0),.core (.natBranch 63 8 normalizePre.length replay)]++gatePost)
    (normalizer : P = normalizePre++(schedulerInitialReportCode normalizePre.length replay).map .core++normalizePost)
    (pc : s.machine.pc = callbackPre.length) (live : s.machine.halted = false) (running : s.done = false)
    (slot : s.machine.nr 1 = 1) (width : s.machine.nr 2 = bits) (offset : s.machine.nr 56 = floor)
    (supported : RegistersSupported regs (activeChildState s.machine childPC))
    (metadata : metadataHead s.machine+9 ≤ floor)
    (metadataPositive : 0 < metadataHead s.machine)
    (empty : SchedulerEmptyLedger s.machine)
    (rowsAt : readOutput (activeChildState s.machine childPC) = rows)
    (decoded : decodeEdits rows.length rows = some edits)
    (valid : applyPieceEdits [] edits = some final) (space : rows.length+4 ≤ 2^bits)
    (firstTag : s.machine.nr 63 = 0),
    let step := bernsteinRoutedStep slots P n m T ε G S
    ∃ callbackTicks normalizeTicks,
      callbackTicks = regs.length*(4*bits+11)+24+(2*(4*bits+6)+8)+3 ∧
      normalizeTicks ≤ 4*bits+24+7*(3*rows.length+1)+((8*bits+54)*edits.length+2)+
        7+((edits.map fun e => (8*bits+60)*pieceEditRecords e).sum+2)+7 ∧
      let origin := (step^[callbackTicks+2] (s,tapes)).1
      let t := step^[normalizeTicks+(callbackTicks+2)] (s,tapes)
      StoredChild regs (atContext origin.machine 1) (activeChildState s.machine childPC) ∧
      SchedulerInitialReplayInput replay childPC bits floor (edits.foldl advancePieceBatches []) t.1 ∧
      SchedulerSavedInitialReport origin.machine t.1.machine ∧
      t.1 = {s with machine := t.1.machine,work := s.work+(normalizeTicks+(callbackTicks+2))} ∧
      t.2 = tapes ∧ t.1.machine.nr 63 = 1 ∧
      (∀ ctx < 2^bits-2-rows.length, 2 ≤ ctx → ∀ j,
        contextBankView t.1.machine.nm floor bits ctx j = 0 ∧
        contextBankView t.1.machine.rm floor bits ctx j = 0) ∧
      (∀ i < floor, t.1.machine.nm i = origin.machine.nm i ∧ t.1.machine.rm i = origin.machine.rm i) ∧
      origin.machine.nr 56 = s.machine.nr 56 ∧ origin.machine.nr 57 = s.machine.nr 57 ∧
      (∀ j : Fin 9, origin.machine.nm (metadataHead (atContext origin.machine 1)+j.val) =
        s.machine.nr (childMetadataRegisters[j.val]'(j.isLt.trans_le (by decide : 9 ≤ childMetadataRegisters.length)))) ∧
      (∀ i < s.machine.nr 56, metadataHead (atContext origin.machine 1)+9 ≤ i →
        origin.machine.nm i = s.machine.nm i ∧ origin.machine.rm i = s.machine.rm i) ∧
      origin.machine.nm (contextAddress bits 1 (floor+childDataCell 0)) = rows.length ∧
      (∀ r ∈ ([38,41,57,58] : List ℕ), t.1.machine.nr r = s.machine.nr r) ∧
      t.1.machine.nr 61 = 2*2^bits ∧
      (∀ i < normalizeTicks, let v := (step^[i+(callbackTicks+2)] (s,tapes)).1
        normalizePre.length ≤ v.machine.pc ∧
        v.machine.pc < normalizePre.length+(schedulerInitialReportCode normalizePre.length replay).length) ∧
      t.1.machine.rm (t.1.machine.nr 57) = s.machine.rm (s.machine.nr 57) ∧
      (∀ forbidden,
        (forbidden < callbackPre.length ∨
          callbackPre.length+(schedulerDecompositionCallback callbackPre.length gatePre.length regs).length ≤ forbidden) →
        (forbidden < gatePre.length ∨ gatePre.length+2 ≤ forbidden) →
        ∀ i < callbackTicks+2, let v := (step^[i] (s,tapes)).1
        v.machine.pc ≠ forbidden ∧ v ∉ schedulerDrawStates P ∧ v.machine.nr 1 = s.machine.nr 1 ∧
        (callbackPre.length < gatePre.length → callbackPre.length < normalizePre.length →
          callbackPre.length < replay → 0 < i → callbackPre.length < v.machine.pc)) ∧
      t.1.machine.rr 62 = s.machine.rr 62) ∧
  (∀ {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    {entry childPC bits floor slots limit strength maxBirth rawRows : ℕ}
    {η : ℝ} {B : ResourceBounds} {regs : List (Bool × ℕ)} {pieces : List PieceBatch}
    {s : InteractionState} {origin : ArithmeticState} {tapes : Fin (slots+1) → BucketTape}
    (ready : SchedulerInitialReplayInput entry childPC bits floor pieces s)
    (saved : SchedulerSavedInitialReport origin s.machine)
    (space : 2 ≤ limit) (reserved : limit ≤ 2^bits-2-rawRows)
    (empty : ∀ ctx < 2^bits-2-rawRows, 2 ≤ ctx → ∀ i,
      contextBankView s.machine.nm floor bits ctx i = 0 ∧ contextBankView s.machine.rm floor bits ctx i = 0),
    let rows := readOutput (activeChildState s.machine childPC)
    let edits := initialSamplerEdits pieces
    ∃ scan : SchedulerPassInvariant regs entry childPC bits 1 floor rows
        ⟨frameRecordCount edits,fun _ => 0,[]⟩ edits s,
      BernsteinReplayMemory true limit origin s.machine ∧
      BernsteinSamplerArchive strength maxBirth slots B η scan.pieces tapes authority) ∧
  (∀ (pieces : List PieceBatch)
    (unique : (pieces.map fun b => b.start.key).Nodup),
    applyPieceEdits [] (initialSamplerEdits pieces) =
      some (((initialSamplerEdits pieces).foldl advancePieceBatches []).map PieceBatch.checkpoint)) ∧
  (∀ (edits : List PieceEdit) (batches : List PieceBatch),
    frameRecordCount (initialSamplerEdits (edits.foldl advancePieceBatches batches)) ≤
      frameRecordCount (initialSamplerEdits batches)+frameRecordCount edits) ∧
  (∀ {regs : List (Bool × ℕ)}
    {entry childPC bits floor limit maxBirth strength slots : ℕ} {rows : Graph} {scan : FrameScanState}
    {edits : List PieceEdit} {q : InteractionState} {first : Bool} {origin : ArithmeticState}
    {B : ResourceBounds} {η : ℝ} {unread : Fin (slots+1) → BucketTape}
    (ready : SchedulerPassInvariant regs entry childPC bits 1 floor rows scan edits q)
    (archive : BernsteinSamplerArchive strength maxBirth slots B η ready.pieces unread)
    (memory : BernsteinReplayMemory first limit origin q.machine)
    (offset : floor = 32*2^bits) (metadata : q.machine.nr 57 = 8*2^bits)
    (packed : 3*(limit*maxBirth+1) < 8*2^bits),
    3*q.machine.nm 0 < floor ∧
    (∀ j < 2^bits, 3*q.machine.nm 0 < q.machine.nr 57+9*j ∧ q.machine.nr 57+9*j+9 ≤ floor) ∧
    (∀ b ∈ scan.batches, metadataHead (atContext q.machine (ready.pieces.slot b.start.key))+9 ≤ floor)) ∧
  (∀ {base seen later : ℕ} {s t : ArithmeticState}
    (frame : SchedulerAdministrativeFrame s t) (bound : s.nr 58 ≤ base+4*seen) (consumed : seen ≤ later),
    t.nr 58 ≤ base+4*later) ∧
  (∀ {base seen lower upper slot key : ℕ} {parents : List ℕ} {edges : Graph} {s t : ArithmeticState}
    (frame : SchedulerPrivateArrays lower upper slot s t (childInputCells parents.length edges.length))
    (bound : s.nr 58 ≤ base+4*seen),
    t.nr 58 ≤ base+4*(seen+pieceEditRecords (.create key parents edges))) ∧
  (∀ {base seen lower upper slot key id : ℕ} {s t : ArithmeticState}
    (frame : SchedulerPrivateArrays lower upper slot s t)
    (bound : s.nr 58 ≤ base+4*seen),
    t.nr 58 ≤ base+4*(seen+pieceEditRecords (.eraseEdge key id))) ∧
  (∀ {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (P scanPre scanPost replayPre replayPost retirePre retirePost : OnlineProgram)
    (gate erase birth childPC bits floor slots limit n m T strength maxBirth activationRate : ℕ) (regs : List (Bool × ℕ))
    (ε η : ℝ) (B : ResourceBounds) (G rows : Graph) (S : Strategy) (ω : BucketTape)
    (edits : List PieceEdit) (batches : List PieceBatch) (s : InteractionState)
    (tapes : Fin (slots+1) → BucketTape) (first : Bool) (origin : ArithmeticState)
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
    (rootFits : 1 < 2^bits) (decoded : decodeEdits rows.length rows = some edits)
    (valid : applyPieceEdits (batches.map PieceBatch.checkpoint) edits =
      some ((edits.foldl advancePieceBatches batches).map PieceBatch.checkpoint))
    (ready : SchedulerPassInvariant regs scanPre.length childPC bits 1 floor rows
      ⟨frameRecordCount edits,fun _ => 0,batches⟩ edits s)
    (archive : BernsteinSamplerArchive strength maxBirth slots B η ready.pieces tapes authority)
    (memory : BernsteinReplayMemory first limit origin s.machine)
    (allocationBudget : s.machine.nr 59+edits.countP PieceEdit.creates ≤ limit)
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
    (Account : ∀ (records work : ℕ) {pieces : List PieceBatch} {q : ArithmeticState},
      SchedulerLiveLedger regs pieces q → Prop)
    (accountInitially : Account 0 0 ready.pieces)
    (accountAdmin : ∀ records work available {before after : List PieceBatch} {q r : ArithmeticState}
      (old : SchedulerLiveLedger regs before q) (next : SchedulerLiveLedger regs after r),
      records ≤ available → SchedulerAdministrativeFrame q r →
      (∀ b ∈ after, b ∈ before ∧ next.slot b.start.key = old.slot b.start.key ∧
        next.paused b.start.key = old.paused b.start.key) →
      Account records work old → Account available work next)
    (arenaFloor : floor = 32*2^bits) (packedBound : 3*(limit*maxBirth+1) < 8*2^bits)
    (arenaRegisters : ∀ q unread, Keep q unread → q.machine.nr 57 = 8*2^bits ∧ q.machine.nr 41 = 8*2^bits)
    (activate : ∀ scan edit rest q unread
      (state : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows scan (edit::rest) q),
      edit ∈ edits →
      BernsteinReplayEdits scan (edit::rest) (edits.foldl advancePieceBatches batches) →
      BernsteinSamplerArchive strength maxBirth slots B η state.pieces unread authority →
      BernsteinReplayMemory first limit origin q.machine →
      Keep q unread →
      Observe q state.pieces unread →
      q.machine.nr 59+(edit::rest).countP PieceEdit.creates ≤ limit →
      (match edit with | .remove _ => False | .create key _ _ | .eraseEdge key _ => .remove key ∉ rest) →
      ∀ records spent, records+pieceEditRecords edit ≤ frameRecordCount edits → Account records spent state.pieces →
      ∃ ticks, let advanced := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)
        ∃ next : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows
            (advanceFrameReplay scan edit) rest advanced.1,
          BernsteinSamplerArchive strength maxBirth slots B η next.pieces advanced.2 authority ∧
          BernsteinReplayMemory first limit origin advanced.1.machine ∧
          advanced.1.outputs = q.outputs ∧ advanced.1.G = q.G ∧ advanced.1.work = q.work+ticks ∧
          advanced.1.machine.nr 59 = q.machine.nr 59+(if edit.creates then 1 else 0) ∧
          (first = true → ticks ≤ activationRate*pieceEditRecords edit) ∧ Keep advanced.1 advanced.2 ∧
          Account (records+pieceEditRecords edit) (spent+ticks) next.pieces ∧
          Observe advanced.1 next.pieces advanced.2),
    ∃ ticks, let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,tapes)
      ∃ finished : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows
          ⟨0,fun _ => 0,edits.foldl advancePieceBatches batches⟩ [] t.1,
        BernsteinSamplerArchive strength maxBirth slots B η finished.pieces t.2 authority ∧
        BernsteinReplayMemory first limit origin t.1.machine ∧ t.1.outputs = s.outputs ∧ t.1.G = s.G ∧
        t.1.machine.nr 59 ≤ s.machine.nr 59+edits.countP PieceEdit.creates ∧
        Keep t.1 t.2 ∧
        ∃ administrative active, t.1.work = s.work+administrative+active ∧
          administrative ≤ (28*bits+158)*edits.length+(8*bits+75)*ready.pieces.retirementRows edits+(8*bits+25) ∧
          (first = true → active ≤ activationRate*frameRecordCount edits) ∧
          Account (frameRecordCount edits) active finished.pieces ∧ Observe t.1 finished.pieces t.2) ∧
  (∀ {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (P callbackPre callbackPost gatePre gatePost normalizePre normalizePost : OnlineProgram)
    (regs : List (Bool × ℕ)) (prepass childPC bits floor slots limit n m T strength maxBirth : ℕ)
    (ε C φ η : ℝ) (B : ResourceBounds) (G : Graph) (S : Strategy) (ω : BucketTape)
    (s : InteractionState) (tapes : Fin (slots+1) → BucketTape) (frame : Snapshot) (later : List Snapshot)
    (callback : P = callbackPre++schedulerDecompositionCallback callbackPre.length gatePre.length regs++callbackPost)
    (gate : P = gatePre++[.core (.natConst 8 0),.core (.natBranch 63 8 normalizePre.length prepass)]++gatePost)
    (normalizer : P = normalizePre++(schedulerInitialReportCode normalizePre.length prepass).map .core++normalizePost)
    (pc : s.machine.pc = callbackPre.length) (live : s.machine.halted = false) (running : s.done = false)
    (slot : s.machine.nr 1 = 1) (width : s.machine.nr 2 = bits) (offset : s.machine.nr 56 = floor)
    (supported : RegistersSupported regs (activeChildState s.machine childPC))
    (metadata : metadataHead s.machine+9 ≤ floor) (metadataPositive : 0 < metadataHead s.machine)
    (empty : SchedulerEmptyLedger s.machine)
    (visible : readOutput (activeChildState s.machine childPC) = frame.H)
    (source : ValidDecompositionTrace C φ n m [] (frame::later))
    (space : frame.H.length+4 ≤ 2^bits) (limitPos : 2 ≤ limit)
    (reserved : limit ≤ 2^bits-2-frame.H.length)
    (firstTag : s.machine.nr 63 = 0),
    ∃ callbackTicks normalizeTicks pieces,
      callbackTicks = regs.length*(4*bits+11)+24+(2*(4*bits+6)+8)+3 ∧
      normalizeTicks ≤ 4*bits+24+7*(3*frame.H.length+1)+((8*bits+54)*frame.H.length+2)+
        7+((8*bits+60)*frame.H.length+2)+7 ∧
      let step := bernsteinRoutedStep slots P n m T ε G S
      let origin := (step^[callbackTicks+2] (s,tapes)).1
      let t := step^[normalizeTicks+(callbackTicks+2)] (s,tapes)
      let report := readOutput (activeChildState t.1.machine childPC)
      let edits := initialSamplerEdits pieces
      let samplers := edits.foldl advancePieceBatches []
      let original := pieces.map PieceBatch.checkpoint
      ∃ ready : SchedulerPassInvariant regs prepass childPC bits 1 floor report
          ⟨frameRecordCount edits,fun _ => 0,[]⟩ edits t.1,
        StoredChild regs (atContext origin.machine 1) (activeChildState s.machine childPC) ∧
        BernsteinReplayMemory true limit origin.machine t.1.machine ∧
        BernsteinSamplerArchive strength maxBirth slots B η ready.pieces t.2 authority ∧
        decodeEdits report.length report = some edits ∧
        applyPieceEdits [] edits = some (samplers.map PieceBatch.checkpoint) ∧
        ValidDecomposition C φ n m frame.G original ∧ ValidDecompositionTrace C φ n m original later ∧
        List.Forall₂ SamplerMatchesPiece pieces samplers ∧ t.1.machine.nr 63 = 1 ∧
        t.1 = {s with machine := t.1.machine,work := s.work+(normalizeTicks+(callbackTicks+2))} ∧
        t.2 = tapes ∧ (∀ i < floor, t.1.machine.nm i = origin.machine.nm i ∧ t.1.machine.rm i = origin.machine.rm i) ∧
        origin.machine.nr 56 = s.machine.nr 56 ∧ origin.machine.nr 57 = s.machine.nr 57 ∧
        (∀ j : Fin 9, origin.machine.nm (metadataHead (atContext origin.machine 1)+j.val) =
          s.machine.nr (childMetadataRegisters[j.val]'j.isLt)) ∧
        (∀ i < s.machine.nr 56, metadataHead (atContext origin.machine 1)+9 ≤ i →
          origin.machine.nm i = s.machine.nm i ∧ origin.machine.rm i = s.machine.rm i) ∧
        frameRecordCount edits ≤ frame.H.length ∧
        origin.machine.nm (contextAddress bits 1 (floor+childDataCell 0)) = frame.H.length ∧
        (∀ r ∈ ([38,41,57,58] : List ℕ), t.1.machine.nr r = s.machine.nr r) ∧
        t.1.machine.nr 61 = 2*2^bits ∧
        t.1.machine.nr 59 = 2 ∧
        (∀ i < normalizeTicks, let v := (step^[i+(callbackTicks+2)] (s,tapes)).1
          normalizePre.length ≤ v.machine.pc ∧
          v.machine.pc < normalizePre.length+(schedulerInitialReportCode normalizePre.length prepass).length) ∧
        t.1.machine.rm (t.1.machine.nr 57) = s.machine.rm (s.machine.nr 57) ∧
        (∀ forbidden,
          (forbidden < callbackPre.length ∨
            callbackPre.length+(schedulerDecompositionCallback callbackPre.length gatePre.length regs).length ≤ forbidden) →
          (forbidden < gatePre.length ∨ gatePre.length+2 ≤ forbidden) →
          ∀ i < callbackTicks+2, let v := (step^[i] (s,tapes)).1
          v.machine.pc ≠ forbidden ∧ v ∉ schedulerDrawStates P ∧ v.machine.nr 1 = s.machine.nr 1 ∧
          (callbackPre.length < gatePre.length → callbackPre.length < normalizePre.length →
            callbackPre.length < prepass → 0 < i → callbackPre.length < v.machine.pc)) ∧
      t.1.machine.rr 62 = s.machine.rr 62) ∧
  (∀ {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (C K samplingK d n m T slots limit strength maxBirth : ℕ)
    (decomposer : OnlineProgram) (ε η : ℝ) (B : ResourceBounds) (G : Graph)
    (S strategy : Strategy) (ω : BucketTape) (tapes : Fin (slots+1) → BucketTape)
    (rootSlot : 1 ≤ slots) (positive : 0 < n) (dense : n < m) (capacity : G.length ≤ m)
    (unit : UnweightedInput G) (limitPos : 2 ≤ limit)
    (configuredStrength : strength = samplingK*(capacityBits m)^2)
    (success : SuccessfulDecomposition decomposer C (schedulerConductance K m) n m T G strategy (tapes ⟨1,by omega⟩))
    (arena : ∀ rows : ℕ, (rows : ℝ) ≤ C*(schedulerConductance K m)⁻¹*(n+m+1)*logCapacity n^5 →
      limit+rows+2 ≤ 2^((d+1)*capacityBits m)),
    bernsteinInitialized_firstReplaySpec (authority := authority) C K samplingK d n m T slots limit strength maxBirth
      decomposer ε η B G S strategy ω tapes rootSlot positive dense capacity unit limitPos configuredStrength success arena)) ∧
  ((∀ (C K samplingK exponent : ℕ) (confidence : ℝ)
    (positiveC : 1 ≤ C) (positiveK : 1 ≤ K),
    ∃ sizeRate workRate : ℝ, 0 < sizeRate ∧ 0 < workRate ∧
      ∀ labels m birth : ℕ, max 2 birth ≤ (max 2 m)^exponent → ∀ ε : ℝ, 0 < ε →
        let b := capacityBits (max 2 m)
        let B := RAMImplementation.sampledTransferBounds (samplingK*b^2) ((b : ℝ)*confidence)
        let η := schedulerAccuracy C (schedulerConductance K m) ε
        let rate := ⌈workRate*logCapacity m^88*ε⁻¹^4⌉₊
        sizeBudget B labels birth η ≤ sizeRate*logCapacity m^4*η⁻¹^2*labels ∧
        initBudget B labels birth η ≤ (rate : ℝ)*(2+labels+birth) ∧
        ∀ j : ℕ, updateBudget B birth j η ≤ (rate : ℝ)*(j+1)) ∧
  (∀ (scheduled : ℕ → ℕ → ℕ → ℕ → OnlineProgram → OnlineProgram)
    (reference : BernsteinSamplerReference)
    (execution : ∀ (h : ℕ) (c : ℝ), 0 < c → ∀ (P : OnlineProgram) (C K : ℕ),
      1 ≤ C → 1 ≤ K → SchedulerDecomposerGuarantee P C K h (c+1) →
      ∃ d : ℕ, ∃ dPos : 1 ≤ d, ∀ samplingK : ℕ, 1 ≤ samplingK →
        ∃ (B : ResourceBounds) (sizeRate : ℝ), PositiveBounds B ∧ 0 ≤ sizeRate ∧
          ∀ (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy),
            0 < n → n < m → 0 < ε → ε < 1/2 → ValidGraph n G → G.length ≤ m →
            WeightBound 0 n G → UnweightedInput G → T ≤ (n+m+2)^h → Measurable S →
            let slots := bernsteinSlotCount d m
            let root := bernsteinRootSlot d m dPos
            let φ := schedulerConductance K m
            let η := schedulerAccuracy C φ ε
            let A := sizeRate*logCapacity m^4*η⁻¹^2
            let sampler := configurableAdditiveProgram 2000 2001
            let program := scheduled C K samplingK d P
            let entry := (schedulerInitializedPrefix C K d).length+(schedulerBootCode 0 samplingK 0).length
            let coordinator := entry+schedulerBodyLength P+schedulerBodyLength sampler
            let loc := schedulerCoordinatorLocations coordinator (schedulerReturnTargets entry P sampler)
              (schedulerRegisters P sampler) schedulerRetireHandler schedulerReconcileHandler
            let pieceEntry := entry+schedulerBodyLength P
            A*(C*n*logCapacity m^3) ≤ sizeBudget B n m ε ∧
            ∀ tapes : Fin (slots+1) → BucketTape,
              (∀ slot i, tapes slot i ∈ Set.Ico (0 : ℝ) 1) →
              SuccessfulDecomposition P C φ n m T G
                (schedulerInducedStrategy slots coordinator loc.child loc.resume program n m T ε G S tapes root)
                (tapes root) →
              (∀ slot, tapes ∉ bernsteinChildBad slots pieceEntry coordinator loc.child loc.resume samplingK
                n m T program ε (c+1+(d : ℝ)) η G S slot) →
              Nonempty (BernsteinFramePath slots program B C φ ε A n m T G S tapes)),
    BernsteinScheduledDriver scheduled) ∧
  (∀ (reference : BernsteinSamplerReference)
    (run : BernsteinInitializedExecution),
    BernsteinScheduledDriver bernsteinInitializedSchedulerProgram) ∧
  (∀ (reference : BernsteinSamplerReference)
    (execution : BernsteinInitializedExecution),
    bernsteinTheorem58 → DecrementalExpanderSparsification → DenseUnweightedScheduler)) ∧
  ((∀ {P decomposer : OnlineProgram} {rootEntry : ℕ} {regs : List (Bool × ℕ)}
    {slots pieceEntry n m T bits time : ℕ} {ε φ η : ℝ} {G : Graph}
    {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {origin root : ArithmeticState} {s : InteractionState}
    (position : BernsteinCheckpointTime P slots n m T ε G S full time (s,unread))
    (allocated : 1 < s.machine.nr 59)
    (onlyRoot : ∀ i < time,
      let q := ((bernsteinRoutedStep slots P n m T ε G S)^[i]
        (({G := G} : InteractionState),full)).1
      q.machine.pc = pieceEntry ∨ q ∈ schedulerDrawStates P → q.machine.nr 1 ≤ 1)
    (parameters : BernsteinReplayParameters bits true η s.machine)
    (buffers : BernsteinRootBuffers decomposer rootEntry regs n m φ G origin root)
    (rootFrame : BernsteinRootBufferFrame buffers.buffer origin s.machine)
    (above : ∀ j, 17 ≤ j → j ≤ 20 → 18*2^bits ≤ buffers.buffer.nr j)
    (reservation : BernsteinRootReservation buffers.buffer (s.machine.nr 58)),
    Bernstein59ParkedAt P decomposer rootEntry regs slots pieceEntry n m T bits
      true ε φ η G S full origin root s unread) ∧
  (∀ {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (C K samplingK d n m T slots limit strength maxBirth : ℕ)
    (decomposer : OnlineProgram) (ε η : ℝ) (B : ResourceBounds) (G : Graph)
    (S strategy : Strategy) (ω : BucketTape) (full : Fin (slots+1) → BucketTape)
    (hasRoot : 1 ≤ slots) (positive : 0 < n) (dense : n < m)
    (capacity : G.length ≤ m) (unit : UnweightedInput G) (limitPos : 2 ≤ limit)
    (configuredStrength : strength = samplingK*(capacityBits m)^2)
    (accuracy : η = schedulerAccuracy C (schedulerConductance K m) ε)
    (success : SuccessfulDecomposition decomposer C (schedulerConductance K m) n m T G strategy
      (full ⟨1,by omega⟩))
    (arena : ∀ rows : ℕ, (rows : ℝ) ≤ C*(schedulerConductance K m)⁻¹*(n+m+1)*logCapacity n^5 →
      limit+rows+2 ≤ 2^((d+1)*capacityBits m)),
    bernstein59_boot_to_first_passSpec (authority := authority) C K samplingK d n m T slots limit strength maxBirth
      decomposer ε η B G S strategy full hasRoot)) ∧
  ((∀ (P pre post child : OnlineProgram) (regs : List (Bool × ℕ))
    (n m T resume slots maxBirth : ℕ) (C φ ε A : ℝ) (B samplerBounds : ResourceBounds)
    (G : Graph) (S : Strategy) (ω : BucketTape) (tapes : Fin (slots+1) → BucketTape)
    (layout : P = pre ++ schedulerPublishCode pre.length resume regs ++ post)
    (nonnegative : 0 ≤ ε*φ^5/(2*C^2))
    (zeroBudget : (0 : ℝ) ≤ updateBudget B m 0 ε)
    (carry : Snapshot → Snapshot → (InteractionState × (Fin (slots+1) → BucketTape)) → Prop)
    (startupRun :
      let step := bernsteinRoutedStep slots P n m T ε G S
      ∃ ticks,
        let arrived := step^[ticks] (({G := G} : InteractionState),tapes)
        let frame := publicationSnapshot arrived.1
        arrived.1.outputs = [] ∧ (frame.work : ℝ) ≤ initBudget B n m ε ∧
          Nonempty (BernsteinPublishReady pre child regs C φ ε A samplerBounds n m maxBirth arrived.1) ∧
          carry frame frame (step arrived))
    (unitUpdate :
      let step := bernsteinRoutedStep slots P n m T ε G S
      ∀ first prior state, BernsteinAfterPublication pre n m prior state.1 → carry first prior state →
        state.1.done = false → ValidGraph n state.1.G → state.1.G.length ≤ m → UnweightedInput state.1.G →
        ∀ add id u v, state.1.message = forwardedMessage add id u v 1 →
          state.1.outputs.length < T+1 ∧
          ∃ ticks,
            let arrived := step^[ticks] state
            let frame := publicationSnapshot arrived.1
            arrived.1.outputs = state.1.outputs ∧
              (frame.work : ℝ)-first.work ≤ updateBudget B m state.1.outputs.length ε ∧
              Nonempty (BernsteinPublishReady pre child regs C φ ε A samplerBounds n m maxBirth arrived.1) ∧
              carry first frame (step arrived)),
    Nonempty (BernsteinFramePath slots P B C φ ε A n m T G S tapes)) ∧
  (∀ {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    {P replayPre replayPost gatePre gatePost restorePre restorePost publishPre : OnlineProgram}
    {regs : List (Bool × ℕ)} {erase birth bits floor slots n m T maxBirth strength childPC : ℕ}
    {ε C φ A : ℝ} {B : ResourceBounds} {G : Graph} {S : Strategy}
    {s : InteractionState} {tapes : Fin (slots+1) → BucketTape} (ω : BucketTape)
    (replay : P = replayPre++(schedulerFrameReplayCode replayPre.length gatePre.length erase birth).map .core++replayPost)
    (gate : P = gatePre++[.core (.natConst 8 1),.core (.natBranch 63 8 restorePre.length publishPre.length)]++gatePost)
    (restore : P = restorePre++(schedulerInitialRestoreCode restorePre.length publishPre.length).map .core++restorePost)
    (ready : BernsteinReplayExit replayPre.length regs C φ ε A B bits floor slots n m maxBirth strength childPC s tapes authority),
    ∃ ticks, let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,tapes)
      t.1 = {s with machine := t.1.machine,work := s.work+ticks} ∧ t.2 = tapes ∧ t.1.machine.nr 63 = 2 ∧
        StoredChild regs (atContext t.1.machine 1) ready.root ∧
        ticks = bernsteinReplayExitTicks s.machine ∧
        SchedulerRootRestoreFrame s.machine t.1.machine ∧
        ∃ next : BernsteinPublishReady publishPre (RAMImplementation.sampledRefreshProgram strength) regs C φ ε A B n m maxBirth t.1,
          next.pieces = ready.pieces ∧ next.samplers = ready.samplers ∧
            BernsteinSamplerArchive strength maxBirth slots B (ε*φ^5/(2*C^2)) next.ledger t.2 authority ∧
            next.ledger.slot = ready.cursor.pieces.slot ∧ next.ledger.paused = ready.cursor.pieces.paused) ∧
  (∀ {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    {P replayPre replayPost gatePre gatePost restorePre restorePost publishPre publishPost decomposer : OnlineProgram}
    {regs : List (Bool × ℕ)} {erase birth bits floor slots n m T maxBirth strength childPC entry resume limit : ℕ}
    {ε C φ A : ℝ} {B : ResourceBounds} {G : Graph} {S strategy : Strategy} {tape : BucketTape}
    {s root : InteractionState} {tapes : Fin (slots+1) → BucketTape} {first : Bool} {origin : ArithmeticState}
    (ω : BucketTape)
    (replay : P = replayPre++(schedulerFrameReplayCode replayPre.length gatePre.length erase birth).map .core++replayPost)
    (gate : P = gatePre++[.core (.natConst 8 1),.core (.natBranch 63 8 restorePre.length publishPre.length)]++gatePost)
    (restore : P = restorePre++(schedulerInitialRestoreCode restorePre.length publishPre.length).map .core++restorePost)
    (publish : P = publishPre++schedulerPublishCode publishPre.length resume regs++publishPost)
    (ready : BernsteinReplayExit replayPre.length regs C φ ε A B bits floor slots n m maxBirth strength childPC s tapes authority)
    (mem : BernsteinReplayMemory first limit origin s.machine)
    (rootYield : BernsteinSourceYield decomposer n m T φ G strategy tape root)
    (hasRoot : ready.root = root.machine) (sameGraph : root.G = s.G)
    (oneFrame : root.outputs.length = s.outputs.length+1)
    (nonnegative : 0 ≤ ε*φ^5/(2*C^2))
    (beforeRoot : BernsteinRootBuffers decomposer entry regs n m φ G origin root.machine)
    (prefixFrame : BernsteinRootBufferFrame beforeRoot.buffer origin s.machine)
    (metadata : metadataHead (atContext origin 1)+9 ≤ origin.nr 56),
    let step := bernsteinRoutedStep slots P n m T ε G S
    let ticks := bernsteinReplayExitTicks s.machine
    let before := step^[ticks] (s,tapes)
    let out := step before
    let frame := publicationSnapshot before.1
    out.1.outputs = s.outputs++[frame] ∧ out.1.work = s.work+(ticks+1) ∧ out.1.work = frame.work ∧ out.2 = tapes ∧
      BernsteinAfterPublication publishPre n m frame out.1 ∧ Nonempty (DenseFrameAssembly C φ ε A n m frame) ∧
      (∃ carried : BernsteinPublishedState decomposer entry regs C φ ε B slots n m T maxBirth strength G strategy tape
        frame out.1 out.2 authority, carried.root = root ∧ carried.pieces = ready.pieces ∧ carried.samplers = ready.samplers ∧
          carried.rootYield.tick = rootYield.tick ∧ carried.rootBuffers.buffer.nr = beforeRoot.buffer.nr ∧
          BernsteinLedgerPublicationMatch ready.cursor.pieces carried.ledger) ∧
      BernsteinReplayMemory false limit out.1.machine out.1.machine ∧ out.1.machine.nr 63 = 2 ∧
      out.1.machine.nr 59 = s.machine.nr 59 ∧ SchedulerRootRestoreFrame s.machine out.1.machine) ∧
  (∀ {P replayPre replayPost gatePre gatePost restorePre restorePost publishPre publishPost decomposer : OnlineProgram}
    {regs : List (Bool × ℕ)} {erase birth bits floor slots n m T maxBirth strength childPC entry resume limit : ℕ}
    {rootRate adminRate birthRate eraseRate elapsed : ℕ}
    {ε C φ A : ℝ} {B : ResourceBounds} {G : Graph} {S strategy : Strategy} {tape : BucketTape}
    {s root : InteractionState} {full tapes : Fin (slots+1) → BucketTape} {origin : ArithmeticState}
    {authority : Option (ℕ → Strategy → BucketTape → Prop)} {nativeFirst : Snapshot}
    (ω : BucketTape)
    (replay : P = replayPre++(schedulerFrameReplayCode replayPre.length gatePre.length erase birth).map .core++replayPost)
    (gate : P = gatePre++[.core (.natConst 8 1),.core (.natBranch 63 8 restorePre.length publishPre.length)]++gatePost)
    (restore : P = restorePre++(schedulerInitialRestoreCode restorePre.length publishPre.length).map .core++restorePost)
    (publish : P = publishPre++schedulerPublishCode publishPre.length resume regs++publishPost)
    (ready : BernsteinReplayExit replayPre.length regs C φ ε A B bits floor slots n m maxBirth strength childPC s tapes authority)
    (mem : BernsteinReplayMemory true limit origin s.machine)
    (rootYield : BernsteinSourceYield decomposer n m T φ G strategy tape root)
    (hasRoot : ready.root = root.machine) (sameGraph : root.G = s.G)
    (rootOutput : root.outputs = [nativeFirst]) (initialGraphUnit : UnweightedInput G) (empty : s.outputs = [])
    (allocated : s.machine.nr 59 ≤ 2+nativeFirst.H.length)
    (source : BernsteinSourceContinuation decomposer n m T C φ G strategy tape root ready.pieces)
    (nonnegative : 0 ≤ ε*φ^5/(2*C^2))
    (beforeRoot : BernsteinRootBuffers decomposer entry regs n m φ G origin root.machine)
    (prefixFrame : BernsteinRootBufferFrame beforeRoot.buffer origin s.machine)
    (metadata : metadataHead (atContext origin 1)+9 ≤ origin.nr 56)
    (reach : (bernsteinRoutedStep slots P n m T ε G S)^[elapsed] (({G := G} : InteractionState),full) = (s,tapes)),
    let step := bernsteinRoutedStep slots P n m T ε G S
    let ticks := bernsteinReplayExitTicks s.machine
    let before := step^[ticks] (s,tapes)
    let out := step before
    let frame := publicationSnapshot before.1
    out.1.outputs = [frame] ∧ frame.work = s.work+(ticks+1) ∧
      (∃ current : BernsteinPublicCheckpoint P decomposer entry regs C φ ε B slots n m T maxBirth strength limit
        rootRate adminRate birthRate eraseRate G S strategy tape full frame frame out.1 out.2 authority,
        current.publication.root = root ∧ current.publication.rootBuffers.buffer.nr = beforeRoot.buffer.nr ∧
        BernsteinLedgerPublicationMatch ready.cursor.pieces current.publication.ledger ∧
        current.charge.accounts = List.replicate (out.1.machine.nr 59-2) ⟨0,0,0,0⟩) ∧
      out.1.machine.nr 59 = s.machine.nr 59 ∧ SchedulerRootRestoreFrame s.machine out.1.machine) ∧
  (∀ {P replayPre replayPost gatePre gatePost restorePre restorePost publishPre publishPost decomposer : OnlineProgram}
    {regs : List (Bool × ℕ)} {erase birth bits floor slots n m T maxBirth strength childPC entry resume limit : ℕ}
    {rootRate birthRate eraseRate elapsed : ℕ} {ε C φ A : ℝ} {B : ResourceBounds}
    {G : Graph} {S strategy : Strategy} {tape : BucketTape} {oldState s root : InteractionState}
    {full oldUnread tapes : Fin (slots+1) → BucketTape} {origin : ArithmeticState}
    {authority : Option (ℕ → Strategy → BucketTape → Prop)} {first prior sourceFrame : Snapshot}
    (old : BernsteinPublicCheckpoint P decomposer entry regs C φ ε B slots n m T maxBirth strength limit
      rootRate (256*(bits+1)) birthRate eraseRate G S strategy tape full first prior oldState oldUnread authority)
    (ω : BucketTape)
    (replay : P = replayPre++(schedulerFrameReplayCode replayPre.length gatePre.length erase birth).map .core++replayPost)
    (gate : P = gatePre++[.core (.natConst 8 1),.core (.natBranch 63 8 restorePre.length publishPre.length)]++gatePost)
    (restore : P = restorePre++(schedulerInitialRestoreCode restorePre.length publishPre.length).map .core++restorePost)
    (publish : P = publishPre++schedulerPublishCode publishPre.length resume regs++publishPost)
    (ready : BernsteinReplayExit replayPre.length regs C φ ε A B bits floor slots n m maxBirth strength childPC s tapes authority)
    (mem : BernsteinReplayMemory false limit origin s.machine) (tag : s.machine.nr 63 = 2)
    (rootYield : BernsteinSourceYield decomposer n m T φ G strategy tape root)
    (hasRoot : ready.root = root.machine) (sameGraph : root.G = s.G)
    (source : BernsteinSourceContinuation decomposer n m T C φ G strategy tape root ready.pieces)
    (unitPrefix : ∀ i ≤ rootYield.tick, UnweightedInput (interaction decomposer n m 0 T φ G false strategy tape i).G)
    (reported : root.outputs = old.publication.root.outputs++[sourceFrame]) (publicUnchanged : s.outputs = oldState.outputs)
    (nonnegative : 0 ≤ ε*φ^5/(2*C^2))
    (beforeRoot : BernsteinRootBuffers decomposer entry regs n m φ G origin root.machine)
    (prefixFrame : BernsteinRootBufferFrame beforeRoot.buffer origin s.machine)
    (metadata : metadataHead (atContext origin 1)+9 ≤ origin.nr 56)
    (reached : (bernsteinRoutedStep slots P n m T ε G S)^[elapsed] (oldState,oldUnread) = (s,tapes))
    {editCount retired nativeTicks rootTicks scanTicks childTicks : ℕ}
    (accounts : SchedulerFrameAccounts birthRate eraseRate (old.charge.accounts.map ChildWorkAccount.records).sum
      (old.charge.accounts.map ChildWorkAccount.work).sum sourceFrame.H.length childTicks (s.machine.nr 59))
    (allocated : s.machine.nr 59 ≤ oldState.machine.nr 59+sourceFrame.H.length)
    (nativeBefore : old.nativeFirst.work ≤ old.publication.root.work)
    (nativeWork : root.work = old.publication.root.work+nativeTicks)
    (preWork : oldState.work ≤ s.work)
    (preBudget : s.work ≤ oldState.work+rootTicks+scanTicks+childTicks+2)
    (bitPositive : 0 < bits) (edits : editCount ≤ sourceFrame.H.length) (retire : retired ≤ sourceFrame.H.length+1)
    (rootCharge : rootTicks ≤ rootRate*(nativeTicks+1))
    (scans : scanTicks ≤ (28*bits+158)*editCount+(8*bits+75)*retired+(8*bits+25)),
    let step := bernsteinRoutedStep slots P n m T ε G S
    let ticks := bernsteinReplayExitTicks s.machine
    let before := step^[ticks] (s,tapes)
    let out := step before
    let frame := publicationSnapshot before.1
    out.1.outputs = oldState.outputs++[frame] ∧
      out.1.work = frame.work ∧ out.1.work = s.work+(ticks+1) ∧ out.1.machine.nr 59 = s.machine.nr 59 ∧
      SchedulerRootRestoreFrame s.machine out.1.machine ∧
      ∃ current : BernsteinPublicCheckpoint P decomposer entry regs C φ ε B slots n m T maxBirth strength limit
        rootRate (256*(bits+1)) birthRate eraseRate G S strategy tape full first frame out.1 out.2 authority,
        current.publication.root = root ∧ current.publication.rootBuffers.buffer.nr = beforeRoot.buffer.nr ∧
        BernsteinLedgerPublicationMatch ready.cursor.pieces current.publication.ledger ∧
        current.charge.accounts = accounts.charge.accounts) ∧
  (∀ {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (decomposer : OnlineProgram) (C K samplingK d slots n m T maxBirth strength : ℕ)
    (ε A : ℝ) (B samplerBounds : ResourceBounds) (G : Graph) (S : Strategy) (ω : BucketTape)
    (tapes : Fin (slots+1) → BucketTape)
    (nonnegative : 0 ≤ ε*(schedulerConductance K m)^5/(2*(C : ℝ)^2))
    (zeroBudget : (0 : ℝ) ≤ updateBudget B m 0 ε)
    (carry : Snapshot → Snapshot → (InteractionState × (Fin (slots+1) → BucketTape)) → Prop),
    let child := configurableAdditiveProgram 2000 2001
    let regs := schedulerRegisters decomposer child
    let entry := (schedulerInitializedPrefix C K d).length+(schedulerBootCode 0 samplingK 0).length
    let coordinator := (entry+schedulerBodyLength decomposer)+schedulerBodyLength child
    let loc := schedulerCoordinatorLocations coordinator (schedulerReturnTargets entry decomposer child) regs
      schedulerRetireHandler schedulerReconcileHandler
    let P := bernsteinInitializedSchedulerProgram C K samplingK d decomposer
    let φ := schedulerConductance K m
    let bits := (d+1)*capacityBits m
    let floor := 32*2^bits
    let step := bernsteinRoutedStep slots P n m T ε G S
    (∃ ticks childPC, let exit := step^[ticks] (({G := G} : InteractionState),tapes)
      let atYield := step^[bernsteinReplayExitTicks exit.1.machine] exit
      Nonempty (BernsteinReplayExit loc.replay regs C φ ε A samplerBounds bits floor slots n m maxBirth strength childPC
        exit.1 exit.2 authority) ∧ exit.1.outputs = [] ∧
      ((exit.1.work+bernsteinReplayExitTicks exit.1.machine+1 : ℕ) : ℝ) ≤ initBudget B n m ε ∧
      carry (publicationSnapshot atYield.1) (publicationSnapshot atYield.1) (step atYield)) →
    (∀ pre : OnlineProgram, pre.length = loc.publish → ∀ first prior state,
      BernsteinAfterPublication pre n m prior state.1 → carry first prior state →
      state.1.done = false → ValidGraph n state.1.G → state.1.G.length ≤ m → UnweightedInput state.1.G →
      ∀ add id u v, state.1.message = forwardedMessage add id u v 1 → state.1.outputs.length < T+1 ∧
        ∃ ticks childPC, let exit := step^[ticks] state
          let atYield := step^[bernsteinReplayExitTicks exit.1.machine] exit
          Nonempty (BernsteinReplayExit loc.replay regs C φ ε A samplerBounds bits floor slots n m maxBirth strength childPC
            exit.1 exit.2 authority) ∧ exit.1.outputs = state.1.outputs ∧
          ((exit.1.work+bernsteinReplayExitTicks exit.1.machine+1 : ℕ) : ℝ)-first.work ≤
            updateBudget B m state.1.outputs.length ε ∧ carry first (publicationSnapshot atYield.1) (step atYield)) →
    Nonempty (BernsteinFramePath slots P B C φ ε A n m T G S tapes)) ∧
  (∀ (realize : Bernstein59InstalledBoundaries),
    BernsteinInitializedExecution) ∧
  (∀ (reference : BernsteinSamplerReference)
    (runtime : Bernstein59InstalledBoundaries),
    bernsteinTheorem58 → DecrementalExpanderSparsification → DenseUnweightedScheduler)) := by sorry

end AdaptiveRefresh.Main.Reduction
