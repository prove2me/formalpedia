-- Prove2me | Theorems.hex_2e.hex_c5.Thm_DynApproxIdx_Main_native_fifo_host_input_timeline
-- name    : DynApproxIdx.Main.native_fifo_host_input_timeline
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T18:22:20.364369+00:00
-- url     : https://prove2.me/theorems/2ec5b1bc-b15a-5285-87f4-4849231bc604
-- title:
--   Exact operation boundaries and termination of coin requests on the chronological host run
-- statement:
--   Run the banked machine on an initialization list and the first $j$ external operations. Input is delivered only when a read blocks. Every tick belongs to the actual start and first-completion interval of the corresponding operation, and each reachable operation start occurs along this timeline. The last operation produces an output exactly when the physical host reaches a blocked state and remains there, with the result equal to the difference between the output logs of that state and its canonical operation start. For any matched pair of tapes the chronological demand and the virtual next-request oracle both stop at the coin count of this actual final state. The result holds for arbitrary finite input streams and includes partial or divergent operation histories.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Equivalence of the chronological oracle execution and the standard online operation semantics for two-phase replay.

import Definitions.hex_25.hex_9a.Def_DynApproxIdx_Main_NativeReplayTrace

namespace DynApproxIdx.Main
open DynBrooks NativeFIFO

theorem native_fifo_host_input_timeline {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (inp : List ℕ)
    (ops : List (List ℕ)) (last : ℕ) (valid : last ≤ ops.length) :
    let source : HostCursor w:=⟨0,bankInit w inp⟩;let tick:=hostTick L ops last ω;let host:=fun t=>tick^[t] source;
    (∀ t, let u:=host t; u.operation ≤ last ∧ ∃ c a,bankStart L ω inp ops u.operation=some c ∧
      u.machine=bankRun L ω c a ∧ ∀ b<a,¬BankCompleted L (bankRun L ω c b)) ∧
    (∀ i ≤ last,∀ c, bankStart L ω inp ops i=some c → ∃ t,host t=⟨i,c⟩) ∧
    (∀ out, bankOutput L ω inp ops last=some out ↔ ∃ a b c d,a ≤ b ∧ bankStart L ω inp ops last=some c ∧
      host a=⟨last,c⟩ ∧ BankCompleted L d ∧ (∀ r,host (b+r)=⟨last,d⟩) ∧
      out=d.cpu.output.drop c.cpu.output.length) ∧
    ∀ (_scan : OracleScanSpec) (tag : ℕ→ℕ→ℕ) (v : ℕ→BitVec w),
      let ask:=hostOracle L ops last tag;let g:=pairedLaneDemand ask source;
      DemandMatches g ω v → ∀ out,bankOutput L ω inp ops last=some out → ∃ t,
        (host t).operation=last ∧ BankCompleted L (host t).machine ∧
        (∀ m ≥ t,coinHere L (host m)=false) ∧
        demandAt g ω (host t).machine.cpu.coinPos=none ∧
        ask (virtualLanes ask source v (host t).machine.cpu.coinPos).state=none := by sorry

end DynApproxIdx.Main
