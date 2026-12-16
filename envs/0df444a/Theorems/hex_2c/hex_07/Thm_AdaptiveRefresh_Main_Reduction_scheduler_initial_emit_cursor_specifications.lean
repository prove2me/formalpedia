-- Prove2me | Theorems.hex_2c.hex_07.Thm_AdaptiveRefresh_Main_Reduction_scheduler_initial_emit_cursor_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_initial_emit_cursor_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-16T13:02:09.480486+00:00
-- url     : https://prove2.me/theorems/2c070322-3119-548b-9dae-6b900062b7dc
-- title:
--   Appending a birth packet preserves the initial emission invariant
-- statement:
--   The packed packets decode to the emitted edits, and a scan step preserves the cursor, scratch directory and output invariant.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_99.hex_fa.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialEmitCursor

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1150000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

open private initialIncarnation from Definitions.hex_ca.hex_90.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialCollect
open private initialDirectoryWord from Definitions.hex_ca.hex_90.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialCollect
open private initialReportCell from Definitions.hex_f4.hex_75.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialBackup
open private initialBirthsFrom from Definitions.hex_6d.hex_89.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialNormalization
open private initialBirthPacket from Definitions.hex_15.hex_29.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialBirthPacket
open private initialReadEdge from Definitions.hex_92.hex_a1.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialEmitFields
open private initialEmitStamp from Definitions.hex_99.hex_fa.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialEmitCursor
open private initialEmitChoice from Definitions.hex_99.hex_fa.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialEmitCursor

theorem scheduler_initial_emit_cursor_specifications :
  (∀ (packets : List InitialPacket) (fuel : ℕ)
    (enough : packets.length ≤ fuel),
    decodeEdits fuel (packets.flatMap InitialPacket.rows) = some (packets.map InitialPacket.edit)) ∧
  (∀ (packets : List InitialPacket),
    packets.length ≤ (packets.flatMap InitialPacket.rows).length) ∧
  (∀ {bits floor : ℕ} {packets : List InitialPacket}
    {s t : ArithmeticState} (prior : InitialEmitPrefix bits floor packets s) (packet : InitialPacket)
    (stride : s.nr 12 = 2*2^bits)
    (count : t.nr 62 = s.nr 62+packet.rows.length)
    (cursor : t.nr 30 = s.nr 30+s.nr 12*(3*packet.rows.length))
    (written : ∀ i e, packet.rows[i]? = some e →
      initialReadEdge t.nm (s.nr 30+s.nr 12*(3*i)) (s.nr 12) = e)
    (frame : ∀ a, (∀ j < 3*packet.rows.length, a ≠ s.nr 30+s.nr 12*j) → t.nm a = s.nm a),
    InitialEmitPrefix bits floor (packets++[packet]) t) ∧
  (∀ {entry childPC bits floor limit stamp : ℕ} {rows : Graph}
    {book : InitialReportBook} {packets : List InitialPacket} {edit : PieceEdit} {rest target : List PieceEdit}
    {s : InteractionState}
    (ready : InitialEmitCursor entry childPC bits floor limit rows book stamp packets (edit::rest) target s)
    (legal : ∀ key assigned, book.directory key = some assigned → 0 < assigned ∧ assigned ≤ limit)
    (space : limit+4 ≤ 2^bits) (key : ℕ),
    s.machine.nr 53 = s.machine.nm (contextAddress bits (s.machine.nr 52) (floor+key)) ↔
      book.directory key = some stamp) ∧
  (∀ {entry childPC bits floor limit stamp : ℕ} {rows : Graph}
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
      (packets++packet.toList) rest target t) ∧
  (∀ {entry childPC bits floor limit stamp : ℕ} {rows : Graph}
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
    InitialEmitCursor entry childPC bits floor limit rows book (initialEmitStamp stamp edit) packets rest target t) ∧
  (∀ {fuel childPC i key : ℕ} {rows edges : Graph}
    {parents : List ℕ} {rest : List PieceEdit} (s : ArithmeticState)
    (decoded : decodeEdits (fuel+1) (rows.drop i) = some (.create key parents edges::rest))
    (buffer : readOutput (activeChildState s childPC) = rows)
    (cursor : s.nr 28 = physicalChildCell s (3*(i+2)+1))
    (stride : s.nr 12 = 2*2^s.nr 2),
    ∃ labels : Graph, labels.map Edge.id = parents ∧
      (∀ e ∈ edges, unitRow e = e) ∧
      (∀ j e, (labels++edges)[j]? = some e →
        initialReadEdge s.nm (s.nr 28+s.nr 12*(3*j)) (s.nr 12) = e)) := by sorry

end AdaptiveRefresh.Main.Reduction
