-- Prove2me | Theorems.hex_31.hex_96.Thm_DynApproxIdx_Main_native_fifo_matched_job_coins
-- name    : DynApproxIdx.Main.native_fifo_matched_job_coins
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T19:33:46.957538+00:00
-- url     : https://prove2.me/theorems/3196d9d2-9303-5263-b7d6-2364fd33bcd8
-- title:
--   Matched chronological tapes supply the correct source coins in every native job
-- statement:
--   Every coin of the native asynchronous source simulator is supplied by its selected canonical lane from the matched chronological tape. At every reached entry of all nine source images, a source coin reads the correct word and advances exactly its own virtual counter. For each of the six contiguous live and FIFO edit images this extends to every future source coin, even when the job runs forever. Every finite running prefix is physically reached within its native instruction budget, preserves the other lanes’ counts, and has the exact source memory, pending input, marked program counter, and physical coin offset.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Causal random-tape refinement of the actual two-phase FIFO supervisor.

import Definitions.hex_25.hex_9a.Def_DynApproxIdx_Main_NativeReplayTrace

namespace DynApproxIdx.Main
open DynBrooks NativeFIFO

theorem native_fifo_matched_job_coins (linked : LinkedProgramSpec) (scan : OracleScanSpec) (oneStep : StreamingJobStepSpec)
    (R : Program) (cap slice k : ℕ) (σ : List Op) (last op : ℕ) (mode b : Fin 3) :
    let L:=program R cap slice;let loc:=address R cap slice;let name:=if mode=0 then Label.liveImage b else if mode=1 then .initImage b else .jobImage b;
    let id:=if mode=0 then (liveScript k σ op).tag else (backgroundScript k σ op).tag;
    ∀ (w : ℕ) (ω v : ℕ→BitVec w),let ask:=oracle R cap slice k σ last w;let init:=initialCursor w k;
      let seen:=fun r=>(virtualLanes ask init v r).seen;let tick:=hostTick L (σ.map Op.words) last ω;let η:=laneWords id v;
      DemandMatches (pairedLaneDemand ask init) ω v → ∀ (c : BankConfig w) (s : Config w) (header : List ℕ),
      (∃ t,tick^[t] init=⟨op,c⟩) → 5<2^(w-1) → c.cpu.input.length+1<2^(w-1) → c.cpu.pc=loc name →
      c.cpu.mem Reg.one=1 → c.cpu.mem Reg.zero=0 → SourcePCMarks c (sourceMarks R b) R.length s.pc → JobInput c s header →
      (∀ a,c.cells (b.val,a)=s.mem a) → seen c.cpu.coinPos id=s.coinPos →
      (∀ dst,R[s.pc]?=some (.coin dst) → ω c.cpu.coinPos=η s.coinPos ∧
        seen (c.cpu.coinPos+1)=Function.update (seen c.cpu.coinPos) id (s.coinPos+1)) ∧
      (mode≠1 → (∀ i dst,R[(run R η s i).pc]?=some (.coin dst) → ω (c.cpu.coinPos+((run R η s i).coinPos-s.coinPos))=η (run R η s i).coinPos) ∧
        ∀ n,(∀ i < n,jobRunning R (run R η s i)) → ∃ t,n≤t ∧ t≤n*(R.length+25) ∧ let d:=bankRun L ω c t;let y:=run R η s n;
          (∃ a,tick^[a] init=⟨op,d⟩) ∧ d.cpu.pc=loc name ∧ SourcePCMarks d (sourceMarks R b) R.length y.pc ∧
          (∃ h,JobInput d y h) ∧ (∀ a,d.cells (b.val,a)=y.mem a) ∧
          d.cpu.coinPos=c.cpu.coinPos+(y.coinPos-s.coinPos) ∧ seen d.cpu.coinPos id=y.coinPos ∧
          ∀ j≠id,seen d.cpu.coinPos j=seen c.cpu.coinPos j) := by sorry

end DynApproxIdx.Main
