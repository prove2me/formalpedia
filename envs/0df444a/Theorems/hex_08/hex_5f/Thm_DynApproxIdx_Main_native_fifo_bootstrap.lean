-- Prove2me | Theorems.hex_08.hex_5f.Thm_DynApproxIdx_Main_native_fifo_bootstrap
-- name    : DynApproxIdx.Main.native_fifo_bootstrap
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T18:22:12.853361+00:00
-- url     : https://prove2.me/theorems/085ff65d-e9aa-579f-b3e4-ece781bd4001
-- title:
--   Exact initial configuration of the finite FIFO replay supervisor
-- statement:
--   The supervisor starts on the single input $k$. At the first live dispatch it has prepared the source header $(k,2^k)$, selected the initial three bank roles, loaded the compiled service quotas, initialized the phase clock, and set five region bases spaced by $2^{w-5}$. The theorem specifies every core register and the marked program counter for an arbitrary finite source program. All sparse banks stay empty throughout this initialization and the host encounters no blocking read.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Bootstrapping the explicit physical FIFO supervisor for two-phase rebuilding.

import Definitions.hex_c3.hex_23.Def_DynApproxIdx_Main_NativeFIFOController

namespace DynApproxIdx.Main
open DynBrooks NativeFIFO

theorem native_fifo_bootstrap (linked : LinkedProgramSpec) (R : Program) (cap slice w k : ℕ)
    (wide : 5 ≤ w) (kFits : k<2^w) (scaleFits : 2^k+7<2^w) (ω : ℕ→BitVec w) :
    let L:=program R cap slice;let loc:=address R cap slice;let c:=bankInit w [k];
    let scale:=2^k;let stride:=2^(w-5);
    let entries : List (ℕ×ℕ):=[(4,1),(80,k),(84,2),(85,3),(86,5),(87,7),(88,8),(83,cap),(101,slice),(114,131072)]++
      [(34,scale),(47,scale),(33,scale+7),(33,phaseLength scale),(36,1),(37,0),(38,cap),(45,7),(46,8),(41,0),(42,1),(43,2),(66,1),(67,0),(51,0),(52,1),(115,2^w-1),(89,stride-1),(89,stride),(90,stride),(91,2*stride),(92,3*stride),(93,4*stride),(94,5*stride),(81,1),(16,k),(17,scale),(21,2),(20,0)];
    let ticks:=(block R cap slice loc .start).length;let d:=bankRun L ω c ticks;
    d.cpu.pc=loc .runLive ∧ d.cpu.input=[] ∧ d.cpu.output=[] ∧ d.cpu.coinPos=0 ∧
    (∀ i,d.cpu.mem i=if 128 ≤ i ∧ i<128+R.length then (if i=128 then 0-1 else 0)
        else BitVec.ofNat w ((entries.reverse.lookup i).getD 0)) ∧
    SourcePCMarks d (sourceMarks R 0) R.length 0 ∧ JobInput d (initConfig w [k,scale]) [k,scale] ∧
    ∀ j ≤ ticks, (bankRun L ω c j).cells=0 ∧ ¬BankCompleted L (bankRun L ω c j) := by sorry

end DynApproxIdx.Main
