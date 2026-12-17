-- Prove2me | solution 1 for ChachaPolyCt.Inst.lowEq_wrote
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T11:19:31.030853+00:00
-- url     : https://prove2.me/submissions/f1c227cc-5b58-4051-bbc4-85db59a4ee15

import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
section
section
/-!
# Instance layer, part B: stops, steps and calls of the two runs; low equivalence

Development copies (`*_dev`) of the statements `ChachaPolyCt.Inst.*` about the nested stop
`NStop`, one lockstep step of the executable's code, tail calls, monotonicity of `CtCall`, leaf
contracts from lockstep runs, and low equivalence after register and memory updates. Lifted from
q812 (Wrap, Calloc1, Realloc3S, ReallocG, AllocMetaV3_ZZG, Weak, ImplW, ReallocF, ReallocN) and
q794 (Bridge).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace ChachaPolyCt.Inst

/-! ## Not a stop -/

/-! ## One lockstep step of the executable's code -/

/-! ## Calls -/

/-! ## Low equivalence -/

theorem lowEq_wrote_dev {S : Secrets} {A : BitVec 64 → Prop} {s₁ s₂ : State}
    (h : Arm64Ct.LowEq S s₁ s₂) (r₁ r₂ : RegFile) (m₁ m₂ : Memory) (x : BitVec 64)
    (hr : ∀ i, ¬ S.regs i → r₁.read i = r₂.read i)
    (w₁ : Arm64Ct.Wrote A s₁.mem m₁) (w₂ : Arm64Ct.Wrote A s₂.mem m₂) :
    Arm64Ct.LowEq { S with mem := fun a => S.mem a ∨ A a }
      { s₁ with regs := r₁, mem := m₁, pc := x } { s₂ with regs := r₂, mem := m₂, pc := x } := by
  obtain ⟨-, b, c, d, e, f, g, hsp, -, rest⟩ := h
  refine ⟨hr, b, c, d, fun a => ?_, fun a => ?_, fun a ha => ?_, hsp, rfl, rest⟩
  · show m₁.perm a = m₂.perm a
    rw [w₁.perm, w₂.perm]; exact e a
  · show m₁.vmMeta a = m₂.vmMeta a
    rw [w₁.vm, w₂.vm]; exact f a
  · show m₁.read8 a = m₂.read8 a
    have h1 : ¬ S.mem a := fun h => ha (Or.inl h)
    have h2 : ¬ A a := fun h => ha (Or.inr h)
    rw [w₁.rd a h2, w₂.rd a h2]; exact g a h1

end ChachaPolyCt.Inst

end
end

section
open ChachaPolyCt.Inst

open Arm64 Arm64Ct

theorem solution {S : Secrets} {A : BitVec 64 → Prop} {s₁ s₂ : State}
    (h : Arm64Ct.LowEq S s₁ s₂) (r₁ r₂ : RegFile) (m₁ m₂ : Memory) (x : BitVec 64)
    (hr : ∀ i, ¬ S.regs i → r₁.read i = r₂.read i)
    (w₁ : Arm64Ct.Wrote A s₁.mem m₁) (w₂ : Arm64Ct.Wrote A s₂.mem m₂) :
    Arm64Ct.LowEq { S with mem := fun a => S.mem a ∨ A a }
      { s₁ with regs := r₁, mem := m₁, pc := x } { s₂ with regs := r₂, mem := m₂, pc := x } := by
  apply ChachaPolyCt.Inst.lowEq_wrote_dev <;> assumption

end
