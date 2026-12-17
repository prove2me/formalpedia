-- Prove2me | solution 1 for ChachaPolyCt.Inst.munmap_eq
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T11:20:10.432687+00:00
-- url     : https://prove2.me/submissions/2fee0c33-fb27-499d-8be3-5497a8f7d8ff

import Definitions.hex_71.hex_55.Def_ChachaPolyCt_Inst
import Definitions.hex_49.hex_cd.Def_Arm64v080Ct_Contract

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

theorem h_readReg64_gpr (s : State) (i : BitVec 5) (h : i ≠ 31#5) :
    s.readReg64 (.gpr i) = s.regs.read i := by
  unfold CpuState.readReg64
  simp [h]

/-! ## The kernel's result at each call -/

/-! ## Normal returns -/

/-! ## Cross-run agreement of the non-placing calls -/

theorem h_allPerm_congr {m₁ m₂ : Memory} (hp : ∀ a, m₁.perm a = m₂.perm a) (p : Option Perm → Bool) :
    ∀ (n : Nat) (a : BitVec 64), m₁.allPerm p a n = m₂.allPerm p a n
  | 0, _ => rfl
  | n + 1, a => by
    unfold Mem.allPerm
    rw [hp a, h_allPerm_congr hp p n]

theorem h_rr64_eq {s₁ s₂ : State} (h : ArgEq s₁ s₂) (i : BitVec 5) (hi : i.toNat ≤ 5 ∨ i.toNat = 8)
    (h31 : i ≠ 31#5) : s₂.readReg64 (.gpr i) = s₁.readReg64 (.gpr i) := by
  rw [h_readReg64_gpr _ _ h31, h_readReg64_gpr _ _ h31, h i hi]

theorem munmap_eq_dev {s₁ s₂ : State} (h : Arm64Ct.PlacementView s₁ s₂) :
    (execMunmap s₁).regs.read 0 = (execMunmap s₂).regs.read 0 ∧
      (execMunmap s₁).status = (execMunmap s₂).status := by
  obtain ⟨hr, hp, hv, hph, hst⟩ := h
  have r0 := h_rr64_eq hr 0#5 (by decide) (by decide)
  have r1 := h_rr64_eq hr 1#5 (by decide) (by decide)
  have ha := h_allPerm_congr hp
  unfold execMunmap
  simp only [show Reg.x0 = .gpr 0#5 from rfl, show Reg.x1 = .gpr 1#5 from rfl, r0, r1, ← ha]
  split
  · exact ⟨rfl, hst⟩
  split
  · exact ⟨hr 0 (by decide), rfl⟩
  · exact ⟨rfl, hst⟩

/-! ## One `svc #0` in lockstep -/

end ChachaPolyCt.Inst

end
end

section
open ChachaPolyCt.Inst

open Arm64 Arm64Ct

theorem solution {s₁ s₂ : State} (h : Arm64Ct.PlacementView s₁ s₂) :
    (execMunmap s₁).regs.read 0 = (execMunmap s₂).regs.read 0 ∧
      (execMunmap s₁).status = (execMunmap s₂).status := by
  apply ChachaPolyCt.Inst.munmap_eq_dev <;> assumption

end
