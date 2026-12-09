-- Prove2me | Theorems.hex_05.hex_7b.Thm_DynApproxIdx_Main_native_fifo_service_boundary_footprint
-- name    : DynApproxIdx.Main.native_fifo_service_boundary_footprint
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T20:30:09.885282+00:00
-- url     : https://prove2.me/theorems/057b8574-68d3-5193-bb69-de526ff0e991
-- title:
--   Bound the reached service state on both ready and suspended background lanes
-- statement:
--   At the service entry, including a direct bypass into reclamation when the initializer is pending, the occupied cells plus ten launch temporaries fit within 600 times one plus the current scale, the two source budgets, and the exact remaining retirement.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Online execution of a live operation in phase replay.

import Definitions.hex_a5.hex_ed.Def_DynApproxIdx_Main_NativeOperationServiceBoundary
import Definitions.hex_19.hex_9f.Def_DynApproxIdx_Main_NativeBatchLane

namespace DynApproxIdx.Main
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO DynApproxIdx.Main.NativeFIFO.SnapshotArenas

theorem native_fifo_service_boundary_footprint (R:Program) (cap slice k:ℕ) (flush:Flushes cap) (hk:1≤k) (σ:List Op) (valid:ValidSeq σ) (last i:ℕ)
    (o:Op) (got:σ[i]?=some o) {w:ℕ} (ω v:ℕ→BitVec w)
    (st c:BankConfig w) (before:ℕ) (S T:ℝ) :
    let op:=i+1;let L:=program R cap slice;let A:=liveScript k σ op;let B:=backgroundScript k σ op
    let p:=onlineReplay k cap σ i;let ctl:=p.1;let bg:=ctl.roles.background;let size:=prefixSize k σ B.start;let liveSize:=prefixSize k σ A.start
    let η:=laneWords B.tag v;let prior:=p.2.background;let z:=ctl.queue;let ar:=releasedEdit (some o)
    let m:=retiredCells L ω k σ B.start;let old:=m-sweptSlots m (phaseLength ctl.baseSize) ctl.age
    bankStart L ω [k] (σ.map Op.words) op=some st → bankRun L ω st before=c → ServiceBoundary R cap slice k σ last i ω v o c →
    SourceJobCells R η k size B.history T → SourceJobCells R (laneWords A.tag v) k liveSize A.history S →
    c.cells.support.card+10≤600*(1+nAt k σ op)+⌊S⌋₊+⌊T⌋₊+old := by sorry
end DynApproxIdx.Main
