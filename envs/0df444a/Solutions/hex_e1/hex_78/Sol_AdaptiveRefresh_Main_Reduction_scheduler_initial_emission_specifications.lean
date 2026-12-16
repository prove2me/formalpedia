-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_initial_emission_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-16T13:16:12.781494+00:00
-- url     : https://prove2.me/submissions/9e1fcfc5-d1de-43ba-b247-933a9014eb3b

import Definitions.hex_99.hex_fa.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialEmitCursor
import Theorems.hex_2c.hex_07.Thm_AdaptiveRefresh_Main_Reduction_scheduler_initial_emit_cursor_specifications
import Theorems.hex_c1.hex_41.Thm_AdaptiveRefresh_Main_Reduction_scheduler_initial_emit_birth_specifications
import Theorems.hex_3d.hex_71.Thm_AdaptiveRefresh_Main_Reduction_scheduler_initial_collect_step_specifications
import Theorems.hex_2e.hex_f8.Thm_AdaptiveRefresh_Main_Reduction_scheduler_initial_backup_specifications
import Theorems.hex_b4.hex_2a.Thm_AdaptiveRefresh_Main_Reduction_scheduler_prepass_execution_specifications
import Theorems.hex_a4.hex_48.Thm_AdaptiveRefresh_Main_Reduction_scheduler_frame_normalization_specifications
import Theorems.hex_5d.hex_5c.Thm_AdaptiveRefresh_Main_Reduction_scheduler_packed_row_specifications

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1150000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

open private initialReportCell from Definitions.hex_f4.hex_75.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialBackup
open private emitInitialBirth from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private initialEmitStamp from Definitions.hex_99.hex_fa.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialEmitCursor
open private initialEmitChoice from Definitions.hex_99.hex_fa.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialEmitCursor
open private scanEditTag from Definitions.hex_88.hex_ef.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialCollectSteps
open private scanEditKey from Definitions.hex_88.hex_ef.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialCollectSteps
open private initialIncarnation from Definitions.hex_ca.hex_90.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialCollect
open private initialBirthPacket from Definitions.hex_15.hex_29.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialBirthPacket
open private initialReadEdge from Definitions.hex_92.hex_a1.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialEmitFields
open private writeInitialBirth from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram

private theorem InitialEmitPrefix.append : (∀ {bits floor : ℕ} {packets : List InitialPacket}
    {s t : ArithmeticState} (prior : InitialEmitPrefix bits floor packets s) (packet : InitialPacket)
    (stride : s.nr 12 = 2*2^bits)
    (count : t.nr 62 = s.nr 62+packet.rows.length)
    (cursor : t.nr 30 = s.nr 30+s.nr 12*(3*packet.rows.length))
    (written : ∀ i e, packet.rows[i]? = some e →
      initialReadEdge t.nm (s.nr 30+s.nr 12*(3*i)) (s.nr 12) = e)
    (frame : ∀ a, (∀ j < 3*packet.rows.length, a ≠ s.nr 30+s.nr 12*j) → t.nm a = s.nm a),
    InitialEmitPrefix bits floor (packets++[packet]) t) :=
  scheduler_initial_emit_cursor_specifications.2.2.1

private theorem InitialEmitCursor.matches_directory : (∀ {entry childPC bits floor limit stamp : ℕ} {rows : Graph}
    {book : InitialReportBook} {packets : List InitialPacket} {edit : PieceEdit} {rest target : List PieceEdit}
    {s : InteractionState}
    (ready : InitialEmitCursor entry childPC bits floor limit rows book stamp packets (edit::rest) target s)
    (legal : ∀ key assigned, book.directory key = some assigned → 0 < assigned ∧ assigned ≤ limit)
    (space : limit+4 ≤ 2^bits) (key : ℕ),
    s.machine.nr 53 = s.machine.nm (contextAddress bits (s.machine.nr 52) (floor+key)) ↔
      book.directory key = some stamp) :=
  scheduler_initial_emit_cursor_specifications.2.2.2.1

private theorem InitialEmitCursor.rejoin : (∀ {entry childPC bits floor limit stamp : ℕ} {rows : Graph}
    {book : InitialReportBook} {packets : List InitialPacket} {edit : PieceEdit} {rest target : List PieceEdit}
    {s t : InteractionState}
    (ready : InitialEmitCursor entry childPC bits floor limit rows book stamp packets (edit::rest) target s)
    (space : limit+4 ≤ 2^bits)
    (pc : t.machine.pc = entry) (live : t.machine.halted = false) (running : t.done = false)
    (count : t.machine.nr 60 = s.machine.nr 60-pieceEditRecords edit)
    (cursor : t.machine.nr 28 = physicalChildCell s.machine
      (3*(rows.length-frameRecordCount (edit::rest)+pieceEditRecords edit)+1))
    (slot : t.machine.nr 1 = s.machine.nr 1) (width : t.machine.nr 2 = s.machine.nr 2)
    (offset : t.machine.nr 56 = s.machine.nr 56) (stride : t.machine.nr 12 = s.machine.nr 12)
    (real : t.machine.rm = s.machine.rm)
    (outside : ∀ ctx < 2^bits, ctx ≠ 1 → ∀ i,
      t.machine.nm (contextAddress bits ctx (floor+i)) = s.machine.nm (contextAddress bits ctx (floor+i)))
    (packet : Option InitialPacket) (decoded : packet.map InitialPacket.edit = initialEmitChoice book stamp edit)
    (size : (packet.toList.flatMap InitialPacket.rows).length ≤ pieceEditRecords edit)
    (written : InitialEmitPrefix bits floor (packets++packet.toList) t.machine)
    (next : t.machine.nr 53 = initialIncarnation bits (initialEmitStamp stamp edit))
    (directory : t.machine.nr 52 = s.machine.nr 52) (root : t.machine.nr 54 = s.machine.nr 54)
    (one : t.machine.nr 9 = s.machine.nr 9),
    InitialEmitCursor entry childPC bits floor limit rows book (initialEmitStamp stamp edit)
      (packets++packet.toList) rest target t) :=
  scheduler_initial_emit_cursor_specifications.2.2.2.2.1

private theorem initialEmissionImported_initialEmit_noPacket : (∀ {entry childPC bits floor limit stamp : ℕ} {rows : Graph}
    {book : InitialReportBook} {packets : List InitialPacket} {edit : PieceEdit} {rest target : List PieceEdit}
    {s t : InteractionState}
    (ready : InitialEmitCursor entry childPC bits floor limit rows book stamp packets (edit::rest) target s)
    (space : limit+4 ≤ 2^bits)
    (choice : initialEmitChoice book stamp edit = none)
    (pc : t.machine.pc = entry) (live : t.machine.halted = false) (running : t.done = false)
    (count : t.machine.nr 60 = s.machine.nr 60-pieceEditRecords edit)
    (cursor : t.machine.nr 28 = physicalChildCell s.machine
      (3*(rows.length-frameRecordCount (edit::rest)+pieceEditRecords edit)+1))
    (preserved : ∀ j ∈ ([1,2,9,12,30,52,54,56,62] : List ℕ), t.machine.nr j = s.machine.nr j)
    (nat : t.machine.nm = s.machine.nm) (real : t.machine.rm = s.machine.rm)
    (next : t.machine.nr 53 = initialIncarnation bits (initialEmitStamp stamp edit)),
    InitialEmitCursor entry childPC bits floor limit rows book (initialEmitStamp stamp edit) packets rest target t) :=
  scheduler_initial_emit_cursor_specifications.2.2.2.2.2.1

private theorem initialEmissionImported_initialEmit_payload : (∀ {fuel childPC i key : ℕ} {rows edges : Graph}
    {parents : List ℕ} {rest : List PieceEdit} (s : ArithmeticState)
    (decoded : decodeEdits (fuel+1) (rows.drop i) = some (.create key parents edges::rest))
    (buffer : readOutput (activeChildState s childPC) = rows)
    (cursor : s.nr 28 = physicalChildCell s (3*(i+2)+1))
    (stride : s.nr 12 = 2*2^s.nr 2),
    ∃ labels : Graph, labels.map Edge.id = parents ∧
      (∀ e ∈ edges, unitRow e = e) ∧
      (∀ j e, (labels++edges)[j]? = some e →
        initialReadEdge s.nm (s.nr 28+s.nr 12*(3*j)) (s.nr 12) = e)) :=
  scheduler_initial_emit_cursor_specifications.2.2.2.2.2.2

private theorem initialEmissionImported_writeInitialBirth_online : (∀ (P pre post : OnlineProgram) (again n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (labels edges : Graph) (good : Edge → Bool)
    (layout : P = pre++(writeInitialBirth pre.length again).map .core++post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (zero : s.machine.nr 8 = 0) (positive : 0 < s.machine.nr 12)
    (parents : s.machine.nr 10 = labels.length) (nrEdges : s.machine.nr 11 = edges.length)
    (data : ∀ i e, (labels++edges)[i]? = some e →
      initialReadEdge s.machine.nm (s.machine.nr 28+s.machine.nr 12*(3*i)) (s.machine.nr 12) = e)
    (flags : ∀ e ∈ edges, good e = true ↔ s.machine.nm
      (contextAddress (s.machine.nr 2) (s.machine.nr 46) (s.machine.nr 56+e.id)) = 0)
    (apart : ∀ i j, s.machine.nr 28+s.machine.nr 12*i ≠ s.machine.nr 30+s.machine.nr 12*j)
    (flagApart : ∀ e ∈ edges, ∀ i, contextAddress (s.machine.nr 2) (s.machine.nr 46) (s.machine.nr 56+e.id) ≠
      s.machine.nr 30+s.machine.nr 12*i),
    let packet := initialBirthPacket (s.machine.nr 27) labels (edges.filter good)
    ∃ ticks ≤ (4*s.machine.nr 2+35)*(2+labels.length+edges.length)+1,
      let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
      t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = again ∧ t.machine.halted = false ∧
      t.machine.nr 28 = s.machine.nr 28+s.machine.nr 12*(3*(labels.length+edges.length)) ∧
      t.machine.nr 30 = s.machine.nr 30+s.machine.nr 12*(3*packet.length) ∧
      t.machine.nr 62 = s.machine.nr 62+packet.length ∧ t.machine.rm = s.machine.rm ∧
      (∀ i e, packet[i]? = some e →
        initialReadEdge t.machine.nm (s.machine.nr 30+s.machine.nr 12*(3*i)) (s.machine.nr 12) = e) ∧
      (∀ address, (∀ i < 3*packet.length, address ≠ s.machine.nr 30+s.machine.nr 12*i) →
        t.machine.nm address = s.machine.nm address) ∧
      t.machine.nr 1 = s.machine.nr 1 ∧ t.machine.nr 9 = 1 ∧
      (∀ j ∈ ([2,12,51,52,53,54,55,56,59,60] : List ℕ), t.machine.nr j = s.machine.nr j)) :=
  scheduler_initial_emit_birth_specifications.1

private theorem initialEmissionImported_initialEmitBirth_dispatch : (∀ (P pre post : OnlineProgram) (again n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre++(emitInitialBirth pre.length again).map .core++post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (one : s.machine.nr 9 = 1),
    ∃ birthPre birthPost skipPre : OnlineProgram,
      P = birthPre++(writeInitialBirth birthPre.length again).map .core++birthPost ∧
      P = embedCoreBlock skipPre skipBirthPayloadCode (.core (.jump again)::post) ∧
      let stamp := s.machine.nr 53
      let desired := s.machine.nm (contextAddress (s.machine.nr 2) (s.machine.nr 52) (s.machine.nr 56+s.machine.nr 27))
      let ticks := 4*s.machine.nr 2+12+(if stamp ≤ desired then 4 else 3)
      let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
      t = {s with machine := t.machine,work := s.work+ticks} ∧
      t.machine.pc = (if stamp = desired then birthPre.length else skipPre.length) ∧ t.machine.halted = false ∧
      t.machine.nr 46 = stamp ∧ t.machine.nr 53 = stamp-1 ∧ t.machine.nr 8 = 0 ∧
      t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
      (∀ j, (j = 1 ∨ j = 2 ∨ 9 ≤ j) → j ≠ 46 → j ≠ 48 → j ≠ 53 → t.machine.nr j = s.machine.nr j)) :=
  scheduler_initial_emit_birth_specifications.2

private theorem initialEmissionImported_initialScan_dispatch : (∀ (P pre post : OnlineProgram)
    (finish remove erase birth childPC bits root floor n m T : ℕ)
    (ε : ℝ) (G rows : Graph) (S : Strategy) (ω : BucketTape)
    (edit : PieceEdit) (rest : List PieceEdit) (s : InteractionState)
    (layout : P = pre++(schedulerEditDispatchCode pre.length finish remove erase birth).map .core++post)
    (ready : SchedulerFrameCursor pre.length childPC bits root floor rows (edit::rest) s),
    let i := rows.length-frameRecordCount (edit::rest)
    let ticks := 2+(if scanEditTag edit = 2 then 14 else 8)+
      (if scanEditTag edit = 0 then 4 else if scanEditTag edit = 1 then 6 else 10)
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.halted = false ∧
    t.machine.pc = (match edit with | .remove _ => remove | .eraseEdge _ _ => erase | .create _ _ _ => birth) ∧
      t.machine.nr 27 = scanEditKey edit ∧ t.machine.nr 60 = s.machine.nr 60-pieceEditRecords edit ∧
      t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
      (∀ j, j ∉ ([8,10,11,13,15,27,28,60] : List ℕ) → t.machine.nr j = s.machine.nr j) ∧
      (match edit with
       | .remove _ => t.machine.nr 28 = physicalChildCell s.machine (3*(i+1)+1)
       | .eraseEdge _ id => t.machine.nr 15 = id ∧ t.machine.nr 28 = physicalChildCell s.machine (3*(i+1)+1)
       | .create _ labels edges => t.machine.nr 10 = labels.length ∧ t.machine.nr 11 = edges.length ∧
          t.machine.nr 28 = physicalChildCell s.machine (3*(i+2)+1))) :=
  scheduler_initial_collect_step_specifications.2.2.1

private theorem initialEmissionImported_initialCollect_finish : (∀ (P pre post : OnlineProgram)
    (finish remove erase birth n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy)
    (ω : BucketTape) (s : InteractionState)
    (layout : P = pre++(schedulerEditDispatchCode pre.length finish remove erase birth).map .core++post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (empty : s.machine.nr 60 = 0),
    (onlineStep P n m 0 T ε G false S ω)^[2] s =
      {s with machine := {s.machine with pc := finish,nr := Function.update s.machine.nr 8 0},work := s.work+2}) :=
  scheduler_initial_collect_step_specifications.2.2.2

private theorem initialEmissionImported_schedulerInitialScratch_address : (∀ {bits scratch other : ℕ}
    (scratchFits : scratch < 2^bits) (otherFits : other < 2^bits) (distinct : scratch ≠ other)
    (a b : ℕ),
    contextAddress bits scratch a ≠ contextAddress bits other b) :=
  scheduler_initial_backup_specifications.2.1

private theorem initialEmissionImported_schedulerSkipBirth_online : (∀ (P pre post : OnlineProgram) (again n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = embedCoreBlock pre skipBirthPayloadCode (.core (.jump again) :: post))
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false),
    let ticks := 4*s.machine.nr 2+13
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = again ∧ t.machine.halted = false ∧
    t.machine.nr 28 = s.machine.nr 28+(s.machine.nr 10+s.machine.nr 11)*(3*(2*2^s.machine.nr 2)) ∧
    t.machine.nr 60 = s.machine.nr 60 ∧ t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    (∀ j, (j = 1 ∨ j = 2 ∨ 8 < j) → j ≠ 28 → t.machine.nr j = s.machine.nr j)) :=
  scheduler_prepass_execution_specifications.2.2.2.2.2.2.1

private theorem initialEmissionImported_frameRecordCount_positive : (∀ (edit : PieceEdit) (rest : List PieceEdit),
    frameRecordCount rest < frameRecordCount (edit :: rest)) :=
  scheduler_frame_normalization_specifications.2.2.2.1

private theorem initialEmissionImported_physicalChildCell_add : (∀ (s : ArithmeticState) (i k : ℕ),
    physicalChildCell s (i+k) = physicalChildCell s i + k*(2*2^s.nr 2)) :=
  scheduler_packed_row_specifications.2.2.2.2.2.2.2.2.2.2.2.1

private theorem replayDecodedHead {entry childPC bits root floor : ℕ} {rows : Graph}
    {edit : PieceEdit} {rest : List PieceEdit} {s : InteractionState}
    (ready : SchedulerFrameCursor entry childPC bits root floor rows (edit::rest) s) :
    ∃ fuel, decodeEdits (fuel+1) (rows.drop (rows.length-frameRecordCount (edit::rest))) = some (edit::rest) := by
  obtain ⟨fuel,decodes⟩ := ready.decodes
  cases fuel with
  | zero =>
    cases eq : rows.drop (rows.length-frameRecordCount (edit::rest)) <;> simp [decodeEdits,eq] at decodes
  | succ fuel => exact ⟨fuel,decodes⟩

private theorem initialEmit_cost_bound (bits payload : ℕ) :
    ((4*bits+35)*(2+payload)+1)+(4*bits+16)+26 ≤ (8*bits+60)*(2+payload) := by
  nlinarith [Nat.zero_le (bits*payload)]

set_option maxHeartbeats 2200000 in
private theorem initialEmit_step (P pre post birthPre birthPost : OnlineProgram)
    (finish childPC bits floor limit n m T : ℕ) (ε : ℝ) (G rows : Graph)
    (S : Strategy) (ω : BucketTape) (book : InitialReportBook)
    (stamp : ℕ) (packets : List InitialPacket) (edit : PieceEdit) (rest target : List PieceEdit)
    (s : InteractionState)
    (parser : P = pre++(schedulerEditDispatchCode pre.length finish pre.length pre.length birthPre.length).map .core++post)
    (birth : P = birthPre++(emitInitialBirth birthPre.length pre.length).map .core++birthPost)
    (space : limit+4 ≤ 2^bits)
    (legal : ∀ key assigned, book.directory key = some assigned → 0 < assigned ∧ assigned ≤ limit)
    (ready : InitialEmitCursor pre.length childPC bits floor limit rows book stamp packets (edit::rest) target s) :
    ∃ ticks ≤ (8*bits+60)*pieceEditRecords edit, ∃ nextPackets,
      let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
      t = {s with machine := t.machine,work := s.work+ticks} ∧
      t.machine.nr 59 = s.machine.nr 59 ∧ t.machine.rm = s.machine.rm ∧
      (∀ a, (∀ i < 3*rows.length+1, a ≠ initialReportCell bits floor 1 i) → t.machine.nm a = s.machine.nm a) ∧
      InitialEmitCursor pre.length childPC bits floor limit rows book (initialEmitStamp stamp edit)
        nextPackets rest target t := by
  let i := rows.length-frameRecordCount (edit::rest)
  let run := onlineStep P n m 0 T ε G false S ω
  let parseTicks := 2+(if scanEditTag edit = 2 then 14 else 8)+
    (if scanEditTag edit = 0 then 4 else if scanEditTag edit = 1 then 6 else 10)
  let p := run^[parseTicks] s
  obtain ⟨parseStatus,pLive,pPC,pKey,pLeft,pNat,pReal,pRegs,pData⟩ :=
    initialEmissionImported_initialScan_dispatch P pre post finish pre.length pre.length birthPre.length childPC bits (2^bits-1)
      floor n m T ε G rows S ω edit rest s parser ready.cursor
  have pRunning : p.done = false := (congrArg InteractionState.done parseStatus).trans ready.cursor.running
  have pKeep (j : ℕ) (hj : j ∈ ([1,2,9,12,30,52,53,54,56,59,62] : List ℕ)) :
      p.machine.nr j = s.machine.nr j := by
    apply pRegs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have pStable (j : ℕ) (hj : j ∈ ([1,2,9,12,30,52,54,56,62] : List ℕ)) :
      p.machine.nr j = s.machine.nr j := by
    apply pKeep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  cases edit with
  | remove key =>
    refine ⟨parseTicks,by simp [parseTicks,scanEditTag,pieceEditRecords],packets,parseStatus,
      pKeep 59 (by decide),pReal,fun a _ => congrFun pNat a,?_⟩
    exact initialEmissionImported_initialEmit_noPacket ready space rfl pPC pLive pRunning pLeft
      (by simpa [i,pieceEditRecords] using pData) pStable
      pNat pReal ((pKeep 53 (by decide)).trans ready.generation)
  | eraseEdge key id =>
    refine ⟨parseTicks,by simp [parseTicks,scanEditTag,pieceEditRecords],packets,parseStatus,
      pKeep 59 (by decide),pReal,fun a _ => congrFun pNat a,?_⟩
    exact initialEmissionImported_initialEmit_noPacket ready space rfl pPC pLive pRunning pLeft
      (by simpa [i,pieceEditRecords] using pData.2) pStable
      pNat pReal ((pKeep 53 (by decide)).trans ready.generation)
  | create key parents edges =>
    obtain ⟨pParents,pEdges,pSource⟩ := pData
    have pWidth : p.machine.nr 2 = bits := (pKeep 2 (by decide)).trans ready.cursor.width
    have pKeyValue : p.machine.nr 27 = key := pKey
    have pOne : p.machine.nr 9 = 1 := (pKeep 9 (by decide)).trans ready.one
    let desired := p.machine.nm (contextAddress (p.machine.nr 2) (p.machine.nr 52) (p.machine.nr 56+p.machine.nr 27))
    let guardTicks := 4*p.machine.nr 2+12+(if p.machine.nr 53 ≤ desired then 4 else 3)
    let q := run^[guardTicks] p
    obtain ⟨writePre,writePost,skipPre,writeLayout,skipLayout,guardStatus,qPC,qLive,flagSlot,generation,qZero,qNat,qReal,qRegs⟩ :=
      initialEmissionImported_initialEmitBirth_dispatch P birthPre birthPost pre.length n m T ε G S ω p birth pPC pLive pRunning pOne
    change q = {p with machine := q.machine,work := p.work+guardTicks} at guardStatus
    change q.machine.pc = (if p.machine.nr 53 = desired then writePre.length else skipPre.length) at qPC
    change q.machine.nm = p.machine.nm at qNat
    change q.machine.rm = p.machine.rm at qReal
    change p = {s with machine := p.machine,work := s.work+parseTicks} at parseStatus
    change p.machine.nm = s.machine.nm at pNat
    change p.machine.rm = s.machine.rm at pReal
    have qRunning : q.done = false := (congrArg InteractionState.done guardStatus).trans pRunning
    have qKeep (j : ℕ) (safe : j = 1 ∨ j = 2 ∨ 9 ≤ j) (h46 : j ≠ 46) (h48 : j ≠ 48) (h53 : j ≠ 53) :
        q.machine.nr j = p.machine.nr j := qRegs j safe h46 h48 h53
    have qWidth : q.machine.nr 2 = bits := (qKeep 2 (by decide) (by decide) (by decide) (by decide)).trans pWidth
    have qStride : q.machine.nr 12 = 2*2^bits := by
      rw [qKeep 12 (by decide) (by decide) (by decide) (by decide),pKeep 12 (by decide),ready.cursor.stride]
    have stride : q.machine.nr 12 = 2*2^q.machine.nr 2 := by rw [qStride,qWidth]
    have qAllocation : q.machine.nr 59 = s.machine.nr 59 :=
      (qKeep 59 (by decide) (by decide) (by decide) (by decide)).trans (pKeep 59 (by decide))
    have qFloor : q.machine.nr 56 = floor := by rw [qKeep 56 (by decide) (by decide) (by decide) (by decide),
      pKeep 56 (by decide),ready.cursor.offset]
    have qSlot : q.machine.nr 1 = 2^bits-1 := by rw [qKeep 1 (by decide) (by decide) (by decide) (by decide),
      pKeep 1 (by decide),ready.cursor.slot]
    have sameCells (j : ℕ) : physicalChildCell q.machine j = physicalChildCell s.machine j := by
      simp [physicalChildCell,qWidth,qFloor,qSlot,ready.cursor.width,ready.cursor.offset,ready.cursor.slot]
    have qSource : q.machine.nr 28 = physicalChildCell q.machine (3*(i+2)+1) := by
      rw [qKeep 28 (by decide) (by decide) (by decide) (by decide),pSource,sameCells]
    have qRows : readOutput (activeChildState q.machine childPC) = rows := by
      rw [← ready.cursor.buffer]
      simp only [readOutput,activeChildState,contextBankView,qNat,pNat,qReal,pReal,qWidth,qFloor,qSlot,
        ready.cursor.width,ready.cursor.offset,ready.cursor.slot]
    have nextGeneration : q.machine.nr 53 = initialIncarnation bits (stamp+1) := by
      rw [generation,pKeep 53 (by decide),ready.generation,initialIncarnation,initialIncarnation]
      omega
    have matchStamp : p.machine.nr 53 = desired ↔ book.directory key = some stamp := by
      simpa only [desired,pKeep 53 (by decide),pWidth,pKeep 52 (by decide),pKeep 56 (by decide),pKeyValue,
        ready.cursor.offset,pNat] using ready.matches_directory legal space key
    have guardBound : guardTicks ≤ 4*bits+16 := by
      dsimp [guardTicks]; rw [pWidth]; split <;> omega
    have totalStatus (t : InteractionState) (k : ℕ)
        (status : t = {q with machine := t.machine,work := q.work+k}) :
        t = {s with machine := t.machine,work := s.work+(k+guardTicks+parseTicks)} := by
      rw [status,guardStatus,parseStatus]
      simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    have stepTime (k : ℕ) : run^[k+guardTicks+parseTicks] s = run^[k] q := by
      simp only [Function.iterate_add_apply]
      rfl
    have cursorAt (width : ℕ) (eq : width = parents.length+edges.length) :
        q.machine.nr 28+q.machine.nr 12*(3*width) =
          physicalChildCell s.machine (3*(i+pieceEditRecords (.create key parents edges))+1) := by
      have index : 3*(i+pieceEditRecords (.create key parents edges))+1 =
          (3*(i+2)+1)+3*width := by simp only [pieceEditRecords]; omega
      rw [← sameCells,index,initialEmissionImported_physicalChildCell_add,← qSource,qWidth,qStride,Nat.mul_comm (3*width)]
    by_cases kept : book.directory key = some stamp
    · have pc : q.machine.pc = writePre.length := by simpa only [if_pos (matchStamp.mpr kept)] using qPC
      obtain ⟨fuel,decoded⟩ := replayDecodedHead ready.cursor
      obtain ⟨labels,labelsEq,unit,data⟩ :=
        initialEmissionImported_initialEmit_payload q.machine decoded qRows qSource stride
      let good (e : Edge) := !(book.erased stamp).contains e.id
      have stampFit : stamp ≤ limit := by
        have pos := initialEmissionImported_frameRecordCount_positive (.create key parents edges) rest
        have bound := ready.range.2
        omega
      have flags : ∀ e ∈ edges, good e = true ↔ q.machine.nm
          (contextAddress (q.machine.nr 2) (q.machine.nr 46) (q.machine.nr 56+e.id)) = 0 := by
        intro e _
        rw [qNat,pNat,qWidth,qFloor,flagSlot,pKeep 53 (by decide),ready.generation,
          ready.memory.flags stamp ready.range.1 stampFit]
        change (!(book.erased stamp).contains e.id) = true ↔
          (if (book.erased stamp).contains e.id then 1 else 0) = (0 : ℕ)
        cases (book.erased stamp).contains e.id <;> decide
      have qDest : q.machine.nr 30 = initialReportCell bits floor 1 (3*(packets.flatMap InitialPacket.rows).length+1) := by
        rw [qKeep 30 (by decide) (by decide) (by decide) (by decide),pKeep 30 (by decide),ready.written.cursor]
      have dest (j : ℕ) : q.machine.nr 30+q.machine.nr 12*j =
          initialReportCell bits floor 1 (3*(packets.flatMap InitialPacket.rows).length+1+j) := by
        rw [qDest,qStride]
        simp only [initialReportCell,contextAddress,childDataCell]
        ring
      have apart : ∀ i j, q.machine.nr 28+q.machine.nr 12*i ≠ q.machine.nr 30+q.machine.nr 12*j := by
        intro a b
        rw [dest b,qSource,stride,Nat.mul_comm (2*2^q.machine.nr 2) a,← initialEmissionImported_physicalChildCell_add]
        simp only [physicalChildCell,qWidth,qFloor,qSlot,initialReportCell]
        exact initialEmissionImported_schedulerInitialScratch_address (by omega) (by omega) (by omega) _ _
      have flagApart : ∀ e ∈ edges, ∀ j, contextAddress (q.machine.nr 2) (q.machine.nr 46) (q.machine.nr 56+e.id) ≠
          q.machine.nr 30+q.machine.nr 12*j := by
        intro e _ j
        rw [dest,qWidth,qFloor,flagSlot,pKeep 53 (by decide),ready.generation,initialReportCell]
        exact initialEmissionImported_schedulerInitialScratch_address (by unfold initialIncarnation; omega) (by omega)
          (by unfold initialIncarnation; omega) _ _
      have labelCount : q.machine.nr 10 = labels.length := by
        rw [qKeep 10 (by decide) (by decide) (by decide) (by decide),pParents,← labelsEq,List.length_map]
      have edgeCount : q.machine.nr 11 = edges.length :=
        (qKeep 11 (by decide) (by decide) (by decide) (by decide)).trans pEdges
      let packet : InitialPacket := ⟨key,labels,edges.filter good⟩
      have qKey : q.machine.nr 27 = key := (qKeep 27 (by decide) (by decide) (by decide) (by decide)).trans pKeyValue
      obtain ⟨ticks,cost,status,pc,live,source,dst,count,real,stored,frame,slot,one,regs⟩ :=
        initialEmissionImported_writeInitialBirth_online P writePre writePost pre.length n m T ε G S ω q labels edges good
          writeLayout pc qLive qRunning qZero (by rw [qStride]; positivity) labelCount edgeCount data flags apart flagApart
      rw [qKey] at dst count stored frame
      let t := run^[ticks] q
      have qWritten : InitialEmitPrefix bits floor packets q.machine := by
        refine ⟨?_,qDest,?_⟩
        · rw [qKeep 62 (by decide) (by decide) (by decide) (by decide),pKeep 62 (by decide),ready.written.count]
        · intro i e hi
          rw [qNat,pNat]; exact ready.written.stored i e hi
      have mapUnit : (edges.filter good).map unitRow = edges.filter good := by
        calc
          _ = (edges.filter good).map id :=
            List.map_congr_left (fun e mem => unit e (List.mem_filter.mp mem).1)
          _ = _ := List.map_id _
      have decodedPacket : (some packet).map InitialPacket.edit = initialEmitChoice book stamp (.create key parents edges) := by
        change some (PieceEdit.create key (labels.map Edge.id) ((edges.filter good).map unitRow)) = _
        rw [labelsEq,mapUnit]
        change some (PieceEdit.create key parents (edges.filter good)) =
          (if book.directory key = some stamp then some (PieceEdit.create key parents (edges.filter good)) else none)
        rw [if_pos kept]
      have size : packet.rows.length ≤ pieceEditRecords (.create key parents edges) := by
        have := List.length_filter_le good edges
        simp only [packet,InitialPacket.rows,initialBirthPacket,pieceEditRecords,List.length_cons,List.length_append,
          ← labelsEq,List.length_map]
        omega
      have labelsLength : labels.length = parents.length := by rw [← labelsEq,List.length_map]
      have roomCost : ticks+guardTicks+parseTicks ≤ (8*bits+60)*pieceEditRecords (.create key parents edges) := by
        rw [qWidth,labelsLength] at cost
        change ticks+guardTicks+26 ≤ (8*bits+60)*(2+parents.length+edges.length)
        have bound := initialEmit_cost_bound bits (parents.length+edges.length)
        rw [← Nat.add_assoc 2] at bound
        exact (Nat.add_le_add_right (Nat.add_le_add cost guardBound) _).trans bound
      refine ⟨ticks+guardTicks+parseTicks,roomCost,packets++[packet],?_⟩
      rw [stepTime]
      have qLeft : q.machine.nr 60 = s.machine.nr 60-pieceEditRecords (.create key parents edges) := by
        rw [qKeep 60 (by decide) (by decide) (by decide) (by decide),pLeft]
      have outside (ctx : ℕ) (fits : ctx < 2^bits) (other : ctx ≠ 1) (j : ℕ) :
          t.machine.nm (contextAddress bits ctx (floor+j)) = s.machine.nm (contextAddress bits ctx (floor+j)) := by
        rw [← pNat,← qNat]
        exact frame _ (fun i _ => by
          rw [dest,initialReportCell]
          exact initialEmissionImported_schedulerInitialScratch_address fits (by omega) other _ _)
      have framed (a : ℕ) (other : ∀ i < 3*rows.length+1, a ≠ initialReportCell bits floor 1 i) :
          t.machine.nm a = s.machine.nm a := by
        rw [← pNat,← qNat]
        apply frame a
        intro j write
        rw [dest]
        apply other
        have room := ready.room
        simp only [frameRecordCount,List.map_cons,List.sum_cons] at room
        change j < 3*packet.rows.length at write
        omega
      exact ⟨totalStatus _ _ status,(regs 59 (by decide)).trans qAllocation,real.trans (qReal.trans pReal),framed,
        ready.rejoin space pc live ((congrArg InteractionState.done status).trans qRunning)
        ((regs 60 (by decide)).trans qLeft) (source.trans (cursorAt _ (by omega)))
        (slot.trans (by rw [qSlot,ready.cursor.slot])) ((regs 2 (by decide)).trans (qWidth.trans ready.cursor.width.symm))
        ((regs 56 (by decide)).trans (qFloor.trans ready.cursor.offset.symm))
        ((regs 12 (by decide)).trans (qStride.trans ready.cursor.stride.symm)) (real.trans (qReal.trans pReal))
        outside (some packet) decodedPacket (by simpa using size)
        (qWritten.append packet qStride count dst stored frame)
        ((regs 53 (by decide)).trans nextGeneration)
        ((regs 52 (by decide)).trans ((qKeep 52 (by decide) (by decide) (by decide) (by decide)).trans (pKeep 52 (by decide))))
        ((regs 54 (by decide)).trans ((qKeep 54 (by decide) (by decide) (by decide) (by decide)).trans (pKeep 54 (by decide))))
        (one.trans ready.one.symm)⟩
    · have pc : q.machine.pc = skipPre.length := by simpa only [if_neg (mt matchStamp.mp kept)] using qPC
      let skipTicks := 4*q.machine.nr 2+13
      let t := run^[skipTicks] q
      obtain ⟨status,pc,live,source,left,nat,real,regs⟩ :=
        initialEmissionImported_schedulerSkipBirth_online P skipPre birthPost pre.length n m T ε G S ω q skipLayout pc qLive qRunning
      change t = {q with machine := t.machine,work := q.work+skipTicks} at status
      change t.machine.pc = pre.length at pc
      change t.machine.halted = false at live
      change t.machine.nr 60 = q.machine.nr 60 at left
      change t.machine.nm = q.machine.nm at nat
      change t.machine.rm = q.machine.rm at real
      change ∀ j, (j = 1 ∨ j = 2 ∨ 8 < j) → j ≠ 28 → t.machine.nr j = q.machine.nr j at regs
      have next : t.machine.nr 53 = initialIncarnation bits (stamp+1) :=
        (regs 53 (by decide) (by decide)).trans nextGeneration
      have keep (j : ℕ) (hj : j ∈ ([1,2,9,12,30,52,54,56,62] : List ℕ)) : t.machine.nr j = s.machine.nr j := by
        have tests : (j = 1 ∨ j = 2 ∨ 9 ≤ j) ∧ j ≠ 28 ∧ j ≠ 46 ∧ j ≠ 48 ∧ j ≠ 53 := by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
          rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (regs j tests.1 tests.2.1).trans
          ((qKeep j tests.1 tests.2.2.1 tests.2.2.2.1 tests.2.2.2.2).trans (pStable j hj))
      have atNext : t.machine.nr 28 = physicalChildCell s.machine (3*(i+pieceEditRecords (.create key parents edges))+1) := by
        rw [source,qKeep 10 (by decide) (by decide) (by decide) (by decide),pParents,
          qKeep 11 (by decide) (by decide) (by decide) (by decide),pEdges,← stride]
        convert cursorAt (parents.length+edges.length) rfl using 1 <;> ring
      have choice : initialEmitChoice book stamp (.create key parents edges) = none := by
        simp [initialEmitChoice,InitialReportBook.emitBirth,newPiece,kept]
      have stopped : t.done = false := (congrArg InteractionState.done status).trans qRunning
      have pending : t.machine.nr 60 = s.machine.nr 60-pieceEditRecords (.create key parents edges) :=
        left.trans ((qKeep 60 (by decide) (by decide) (by decide) (by decide)).trans pLeft)
      have unchangedNat : t.machine.nm = s.machine.nm := nat.trans (qNat.trans pNat)
      have unchangedReal : t.machine.rm = s.machine.rm := real.trans (qReal.trans pReal)
      have finished : InitialEmitCursor pre.length childPC bits floor limit rows book
          (initialEmitStamp stamp (.create key parents edges)) packets rest target t :=
        initialEmissionImported_initialEmit_noPacket ready space choice pc live stopped pending atNext keep unchangedNat unchangedReal next
      refine ⟨skipTicks+guardTicks+parseTicks,?_,packets,?_⟩
      · change 4*q.machine.nr 2+13+guardTicks+26 ≤ (8*bits+60)*(2+parents.length+edges.length)
        rw [qWidth]
        have enough : 1 ≤ 2+parents.length+edges.length := by omega
        have bound := Nat.mul_le_mul_left (8*bits+60) enough
        rw [Nat.mul_one] at bound
        exact (show 4*bits+13+guardTicks+26 ≤ 8*bits+60 by omega).trans bound
      · rw [stepTime]
        exact ⟨totalStatus t skipTicks status,(regs 59 (by decide) (by decide)).trans qAllocation,
          unchangedReal,fun a _ => congrFun unchangedNat a,finished⟩

private theorem initialEmit_run (P pre post birthPre birthPost : OnlineProgram)
    (finish childPC bits floor limit n m T : ℕ) (ε : ℝ) (G rows : Graph)
    (S : Strategy) (ω : BucketTape) (book : InitialReportBook) (suffix target : List PieceEdit)
    (s : InteractionState) (stamp : ℕ) (packets : List InitialPacket)
    (parser : P = pre++(schedulerEditDispatchCode pre.length finish pre.length pre.length birthPre.length).map .core++post)
    (birth : P = birthPre++(emitInitialBirth birthPre.length pre.length).map .core++birthPost)
    (space : limit+4 ≤ 2^bits)
    (legal : ∀ key assigned, book.directory key = some assigned → 0 < assigned ∧ assigned ≤ limit)
    (ready : InitialEmitCursor pre.length childPC bits floor limit rows book stamp packets suffix target s) :
    ∃ ticks ≤ (suffix.map fun e => (8*bits+60)*pieceEditRecords e).sum+2, ∃ nextStamp nextPackets,
      let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
      t = {s with machine := t.machine,work := s.work+ticks} ∧
      t.machine.nr 59 = s.machine.nr 59 ∧ t.machine.rm = s.machine.rm ∧
      (∀ a, (∀ i < 3*rows.length+1, a ≠ initialReportCell bits floor 1 i) → t.machine.nm a = s.machine.nm a) ∧
      InitialEmitCursor finish childPC bits floor limit rows book nextStamp nextPackets [] target t := by
  let run := onlineStep P n m 0 T ε G false S ω
  induction suffix generalizing s stamp packets with
  | nil =>
    have count : s.machine.nr 60 = 0 := by simpa [frameRecordCount] using ready.cursor.count
    have reached := initialEmissionImported_initialCollect_finish P pre post finish pre.length pre.length birthPre.length n m T
      ε G S ω s parser ready.cursor.pc ready.cursor.live ready.cursor.running count
    refine ⟨2,by simp,stamp,packets,?_⟩
    rw [reached]
    refine ⟨rfl,rfl,rfl,fun _ _ => rfl,{ready with
      cursor := {ready.cursor with pc := rfl}
      written := ⟨?_,?_,ready.written.stored⟩}⟩
    · change Function.update s.machine.nr 8 0 62 = _
      rw [Function.update_of_ne (by decide : (62 : ℕ) ≠ 8)]
      exact ready.written.count
    · change Function.update s.machine.nr 8 0 30 = _
      rw [Function.update_of_ne (by decide : (30 : ℕ) ≠ 8)]
      exact ready.written.cursor
  | cons edit suffix ih =>
    obtain ⟨ticks,cost,nextPackets,status,allocation,real,mem,next⟩ :=
      initialEmit_step P pre post birthPre birthPost finish childPC bits floor limit n m T
        ε G rows S ω book stamp packets edit suffix target s parser birth space legal ready
    obtain ⟨more,charge,lastStamp,lastPackets,tailStatus,tailAllocation,tailReal,tailMem,finished⟩ :=
      ih (run^[ticks] s) _ nextPackets next
    refine ⟨more+ticks,?_,lastStamp,lastPackets,?_⟩
    · simp only [List.map_cons,List.sum_cons]
      omega
    · rw [Function.iterate_add_apply]
      refine ⟨?_,tailAllocation.trans allocation,tailReal.trans real,fun a other => (tailMem a other).trans (mem a other),finished⟩
      rw [tailStatus,status]
      simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction
open private initialReportCell from Definitions.hex_f4.hex_75.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialBackup
open private emitInitialBirth from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram

theorem solution :
  ∀ (P pre post birthPre birthPost : OnlineProgram)
    (finish childPC bits floor limit n m T : ℕ) (ε : ℝ) (G rows : Graph)
    (S : Strategy) (ω : BucketTape) (book : InitialReportBook) (suffix target : List PieceEdit)
    (s : InteractionState) (stamp : ℕ) (packets : List InitialPacket)
    (parser : P = pre++(schedulerEditDispatchCode pre.length finish pre.length pre.length birthPre.length).map .core++post)
    (birth : P = birthPre++(emitInitialBirth birthPre.length pre.length).map .core++birthPost)
    (space : limit+4 ≤ 2^bits)
    (legal : ∀ key assigned, book.directory key = some assigned → 0 < assigned ∧ assigned ≤ limit)
    (ready : InitialEmitCursor pre.length childPC bits floor limit rows book stamp packets suffix target s),
    ∃ ticks ≤ (suffix.map fun e => (8*bits+60)*pieceEditRecords e).sum+2, ∃ nextStamp nextPackets,
      let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
      t = {s with machine := t.machine,work := s.work+ticks} ∧
      t.machine.nr 59 = s.machine.nr 59 ∧ t.machine.rm = s.machine.rm ∧
      (∀ a, (∀ i < 3*rows.length+1, a ≠ initialReportCell bits floor 1 i) → t.machine.nm a = s.machine.nm a) ∧
      InitialEmitCursor finish childPC bits floor limit rows book nextStamp nextPackets [] target t :=
  @initialEmit_run

#print axioms solution
