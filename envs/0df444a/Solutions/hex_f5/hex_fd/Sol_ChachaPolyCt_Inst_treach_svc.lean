-- Prove2me | solution 1 for ChachaPolyCt.Inst.treach_svc
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T11:20:24.607552+00:00
-- url     : https://prove2.me/submissions/88d1859a-1dc9-43aa-b385-f01b4c18fab1

import Definitions.hex_71.hex_55.Def_ChachaPolyCt_Inst
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Theorems.hex_c2.hex_a1.Thm_Arm64Ct_fetch_of_codeAt
import Theorems.hex_dd.hex_31.Thm_Arm64Ct_ctTraceEquiv_append
import Theorems.hex_aa.hex_71.Thm_Arm64Ct_ctTraceEquiv_of_clean

section
section
/-!
# Instance layer, part K: system calls under a deterministic kernel

Development copies (`*_dev`) of the statements `ChachaPolyCt.Inst.*` about `svc #0`: its effects,
the kernel's result under `KernelOk` for `brk`, `munmap`, `mprotect`, `mmap`, `mremap`, normal
returns, the cross-run agreement of the non-placing calls, and one `svc #0` in lockstep. Lifted
from q812 (Svc, L2Kern).
-/

open Arm64 Arm64Ct

set_option maxRecDepth 100000

namespace ChachaPolyCt.Inst

/-! ## The `svc` instruction and its effects -/

theorem instEffects_svc_dev (s s' : State) :
    instEffects s s' (.system false 0#16) = linuxSvcEffects s s' := by
  unfold instEffects
  split
  · rfl
  · rfl

/-! ## The kernel's result at each call -/

/-! ## Normal returns -/

/-! ## Cross-run agreement of the non-placing calls -/

/-! ## One `svc #0` in lockstep -/

theorem treach_svc_dev {k : State → State} {St : Bool → State → Prop} {S : Bool → State}
    {Q : (Bool → State) → Prop} {base : BitVec 64} {code : Nat → BitVec 8} {len : Nat}
    (hal : base.toNat % 4 = 0) (hlen : base.toNat + len ≤ 2 ^ 64)
    (pcv : BitVec 64) (o : Nat) (eff : List Effect)
    (hdec : decode (Arm64Ct.codeWord code o) = some (.system false 0#16))
    (ha : pcv = base + BitVec.ofNat 64 o) (ho : o + 4 ≤ len) (h4 : o % 4 = 0)
    (hg : Arm64Ct.GoodAt base code len S) (hpc : ∀ b, (S b).pc = pcv)
    (hns : ∀ b, ¬ St b (S b))
    (he : ∀ b, linuxSvcEffects (S b) (wrapSvcState (S b) (k (S b))) = eff)
    (hc : Arm64Ct.Clean eff)
    (h : Arm64Ct.TReach (kernelProgram k) St (fun b => wrapSvcState (S b) (k (S b))) Q) :
    Arm64Ct.TReach (kernelProgram k) St S Q := by
  obtain ⟨tr, S', hr, hcl, hq⟩ := h
  have hf : ∀ b, (kernelProgram k).fetchMem (S b).mem (S b).pc = some (.system false 0#16) := by
    intro b
    rw [hpc b, Arm64Ct.fetch_of_codeAt (kernelProgram k) (hg b).1 pcv o ha ho h4 hal hlen]
    exact hdec
  have hcl' : Arm64Ct.Clean (.pc pcv :: eff) := by
    intro e he'
    rw [List.mem_cons] at he'
    rcases he' with rfl | h
    · rfl
    · exact hc e h
  refine ⟨fun b => (.pc pcv :: eff) ++ tr b, S', fun b => ?_,
    Arm64Ct.ctTraceEquiv_append (Arm64Ct.ctTraceEquiv_of_clean hcl') hcl, hq⟩
  have hstep : Step (kernelProgram k) (S b) (wrapSvcState (S b) (k (S b))) :=
    Step.exec_svc (hg b).2.1 (hf b) ⟨k (S b), rfl, rfl⟩
  have e : stepEffects (kernelProgram k) (S b) (wrapSvcState (S b) (k (S b))) =
      .pc pcv :: eff := by
    unfold stepEffects
    rw [hf b]
    simp only [instEffects_svc_dev, he b, hpc b]
  rw [← e]
  exact .step (hns b) hstep (hr b)

end ChachaPolyCt.Inst

end
end

section
open ChachaPolyCt.Inst

open Arm64 Arm64Ct

theorem solution {k : State → State} {St : Bool → State → Prop} {S : Bool → State}
    {Q : (Bool → State) → Prop} {base : BitVec 64} {code : Nat → BitVec 8} {len : Nat}
    (hal : base.toNat % 4 = 0) (hlen : base.toNat + len ≤ 2 ^ 64)
    (pcv : BitVec 64) (o : Nat) (eff : List Effect)
    (hdec : decode (Arm64Ct.codeWord code o) = some (.system false 0#16))
    (ha : pcv = base + BitVec.ofNat 64 o) (ho : o + 4 ≤ len) (h4 : o % 4 = 0)
    (hg : Arm64Ct.GoodAt base code len S) (hpc : ∀ b, (S b).pc = pcv)
    (hns : ∀ b, ¬ St b (S b))
    (he : ∀ b, linuxSvcEffects (S b) (wrapSvcState (S b) (k (S b))) = eff)
    (hc : Arm64Ct.Clean eff)
    (h : Arm64Ct.TReach (kernelProgram k) St (fun b => wrapSvcState (S b) (k (S b))) Q) :
    Arm64Ct.TReach (kernelProgram k) St S Q := by
  apply ChachaPolyCt.Inst.treach_svc_dev <;> assumption

end
