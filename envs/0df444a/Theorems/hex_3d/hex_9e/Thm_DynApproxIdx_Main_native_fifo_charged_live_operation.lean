-- Prove2me | Theorems.hex_3d.hex_9e.Thm_DynApproxIdx_Main_native_fifo_charged_live_operation
-- name    : DynApproxIdx.Main.native_fifo_charged_live_operation
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T20:13:54.669479+00:00
-- url     : https://prove2.me/theorems/3d9e8533-0427-5e5a-ad7a-f2313645a85f
-- title:
--   Charge a live external operation from input through source completion
-- statement:
--   From the actual external input instruction, the scheduler parses an edit or streamed query, stages the data in its open log and FIFO, and completes the correct virtual live operation. This part of the round costs at most 54 instructions plus the source simulation factor times the rounded live operation budget plus one. The peak uses each original bystander bank once, one live source memory budget, and at most 15 additional words.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Online execution of a live operation in phase replay.

import Definitions.hex_41.hex_08.Def_DynApproxIdx_Main_PhaseLaunchImage
import Definitions.hex_5d.hex_f3.Def_DynApproxIdx_Main_NativeLaneBoundary

namespace DynApproxIdx.Main
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO

theorem native_fifo_charged_live_operation (linked : LinkedProgramSpec) (scan : OracleScanSpec) (oneStep : StreamingJobStepSpec) (jobs : StreamingJobRunSpec)
    (ingress : ReplayIngressSpec) (R:Program) (cap slice k:ℕ) (flush:Flushes cap) (hk:1≤k) (σ:List Op) (valid:ValidSeq σ)
    (last i:ℕ) (o:Op) (atOp:σ[i]?=some o) (b:Fin 3) {w:ℕ} (width:4*widthReq k σ≤w) (ω v:ℕ→BitVec w)
    (c:BankConfig w) (x:Config w) (n base count tail:ℕ) (U Q S I:ℝ) (qnon:0≤Q) :
    let op:=i+1;let L:=program R cap slice;let loc:=address R cap slice;let A:=liveScript k σ op;let size:=prefixSize k σ A.start
    let past:=(onlineReplay k cap σ i).2.live;let η:=laneWords A.tag v;let init:=initialCursor w k
    let seen:=fun r=>(virtualLanes (oracle R cap slice k σ last w) init v r).seen
    let reach:=fun (d:BankConfig w)=>∃r,(hostTick L (σ.map Op.words) last ω)^[r] init=⟨op,d⟩
    DemandMatches (demand R cap slice k σ last w) ω v → reach c → stateAt R η [k,size] (past.map Op.words) past.length=some x →
    LaneBank R b seen A.tag c x → SourceJobTimes R η k size A.history I U → SourceJobCells R η k size A.history S →
    (∀ κ pat,o=.qry κ pat → LeReal (opTime R η [k,size] (A.history.map Op.words) A.history.length) (U+Q)) →
    c.cpu.pc=loc .waitInput → c.cpu.input=o.words → c.cpu.mem 3=BitVec.ofNat w n →
    c.cpu.mem Reg.live=BitVec.ofNat w b.val → c.cpu.mem Reg.one=1 → c.cpu.mem Reg.zero=0 →
    c.cpu.mem Reg.two=BitVec.ofNat w 2 → c.cpu.mem Reg.three=BitVec.ofNat w 3 → c.cpu.mem Reg.seven=BitVec.ofNat w 7 →
    c.cpu.mem Reg.openLog=BitVec.ofNat w base → c.cpu.mem Reg.openCount=BitVec.ofNat w count →
    c.cpu.mem Reg.tail=BitVec.ofNat w tail → c.cpu.mem (Reg.queueBase+2)=1 →
    base+7*count+7<2^w → tail+1<2^w → (∀ j a,o=.ins j a → j≤n) → (∀j,o=.del j → j<n) →
    ∃ t y,let d:=bankRun L ω c t
      d.cpu.pc=loc .liveDone ∧ d.cpu.input=[] ∧ reach d ∧ complete R η (feed x o.words)=some y ∧
      IsCompleted R y ∧ LaneBank R b seen A.tag d y ∧ d.cpu.output=c.cpu.output++y.output.drop x.output.length ∧
      (∀ j≠A.tag,seen d.cpu.coinPos j=seen c.cpu.coinPos j) ∧ (∀ j≤t,¬BankCompleted L (bankRun L ω c j)) ∧
      t≤54+(⌊U+Q⌋₊+1)*(R.length+25) ∧
      ∀ j≤t,(bankRun L ω c j).cells.support.card≤otherBankCells c b.val+⌊S⌋₊+15 := by sorry
end DynApproxIdx.Main
