-- Prove2me | Theorems.hex_40.hex_44.Thm_DynApproxIdx_Main_native_fifo_sweep_to_external_read
-- name    : DynApproxIdx.Main.native_fifo_sweep_to_external_read
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T20:24:56.249856+00:00
-- url     : https://prove2.me/theorems/40440500-8ee1-5702-8880-f18f02d03cdc
-- title:
--   Finish the native round through reclamation, phase rotation and the next external read
-- statement:
--   From the sweep entry, the real supervisor erases exactly the scheduled increment of the retired bank and reaches the next completed external read. On a phase switch the complete launch image is installed. On an ordinary round there are zero launch steps. The sweep cost is at most six instructions per reclaimed word plus 33, the optional rotation has logarithmic cost, and every prefix uses at most ten words beyond its entry footprint.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Current-scale memory accounting and rotation of the three source banks in dynamic phase rebuilding.

import Definitions.hex_d6.hex_dc.Def_DynApproxIdx_Main_NativePhaseClockImage

namespace DynApproxIdx.Main
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO

theorem native_fifo_sweep_to_external_read (linked : LinkedProgramSpec) (rel : BankRegLinkSpec) (retire : RetirementBankSpec) (clk : PhaseClockSpec)
    (R : Program) (cap slice w : ℕ) (ω : ℕ→BitVec w) (u : BankConfig w) (s : ReplayController) (k : ℕ) (o : Op)
    (m q r : ℕ) (pc : u.cpu.pc=address R cap slice .sweep) (header : NativeClockHeader u s)
    (sp : u.cpu.mem Reg.sweepQuota=BitVec.ofNat w (sweepQuota m q)) (zero : u.cpu.mem Reg.zero=0) (one : u.cpu.mem Reg.one=1)
    (rz : u.cpu.mem (Reg.retireBase+3)=0) (ro : u.cpu.mem (Reg.retireBase+4)=1) (cnt : (bankKeys u s.roles.retired.val).card=m-sweptSlots m q r)
    (min : u.cpu.mem Reg.minimum=BitVec.ofNat w (2^k)) (len : u.cpu.mem Reg.newLength=BitVec.ofNat w (TextScan.nextLength s.textLength o))
    (co : u.cpu.mem (Reg.clockBase+4)=1) (cz : u.cpu.mem (Reg.clockBase+5)=0) (capacity : u.cpu.mem (Reg.clockBase+6)=BitVec.ofNat w cap)
    (seven : u.cpu.mem (Reg.clockBase+13)=BitVec.ofNat w 7) (eight : u.cpu.mem (Reg.clockBase+14)=BitVec.ofNat w 8)
    (mf : m+1<2^(w-1)) (age : 2*(s.age+1)+8<2^(w-1)) (sizeFit : s.baseSize+8<2^(w-1)) (nextSize : max (TextScan.nextLength s.textLength o) (2^k)+8<2^(w-1)) (empty:u.cpu.input=[]) (count:ℕ)
    (openCount:u.cpu.mem Reg.openCount=BitVec.ofNat w count)
    (countFit:2^Nat.clog 2 count<2^(w-1)) (nextFit:2^Nat.clog 2 (max (TextScan.nextLength s.textLength o) (2^k))<2^(w-1)) :
    let L:=program R cap slice;let loc:=address R cap slice;let work:=sweptSlots m q (r+1)-sweptSlots m q r
    let size:=max (TextScan.nextLength s.textLength o) (2^k)
    ∃ a b,a≤6*work+33 ∧ b≤400+R.length+5*(Nat.clog 2 count+Nat.clog 2 size) ∧
      let x:=bankRun L ω u a;let d:=bankRun L ω u (a+b)
      NativeClockHeader x (s.advance k cap o) ∧ (bankKeys x s.roles.retired.val).card=m-sweptSlots m q (r+1) ∧
      x.cells.support.card+work=u.cells.support.card ∧
      d.cpu.pc=loc .waitInput ∧ bankComplete L ω u=some d ∧ BankCompleted L d ∧
      d.cpu.output=u.cpu.output ∧ d.cpu.coinPos=u.cpu.coinPos ∧ d.cpu.input=[] ∧
      (∀ j≤a+b,(bankRun L ω u j).cells.support.card≤u.cells.support.card+10) ∧
      (s.switches=false → b=0 ∧ d=x) ∧ (s.switches=true →
        LaunchImage.view d=LaunchImage.result R true (LaunchImage.view x) count size (s.advance k cap o).roles.background (s.advance k cap o).roles.retired) := by sorry
end DynApproxIdx.Main
