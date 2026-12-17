-- Prove2me | solution 1 for ChachaPolyCt.Inst.treach_nstop_congr
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T11:19:12.976704+00:00
-- url     : https://prove2.me/submissions/4075de2d-e156-4a4b-846e-485b01e219cb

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

theorem treach_nstop_congr_dev {prog : Program} {Outer : BitVec 64 → Prop}
    {s s' S : Bool → State} {Q Q' : (Bool → State) → Prop}
    (h30 : ∀ b, (s' b).regs.read 30 = (s b).regs.read 30) (hsp : ∀ b, (s' b).sp = (s b).sp)
    (hQ : ∀ S', Q' S' → Q S')
    (h : Arm64Ct.TReach prog (fun b => Arm64Ct.NStop Outer (s' b)) S Q') :
    Arm64Ct.TReach prog (fun b => Arm64Ct.NStop Outer (s b)) S Q := by
  have e : ∀ b, Arm64Ct.NStop Outer (s' b) = Arm64Ct.NStop Outer (s b) := fun b => by
    funext u; unfold Arm64Ct.NStop Arm64Ct.CallStop; rw [h30 b, hsp b]
  obtain ⟨tr, S', h1, h2, h3⟩ := h
  refine ⟨tr, S', fun b => ?_, h2, hQ _ h3⟩
  have := h1 b
  dsimp only at this ⊢
  rw [e b] at this
  exact this

/-! ## One lockstep step of the executable's code -/

/-! ## Calls -/

/-! ## Low equivalence -/

end ChachaPolyCt.Inst

end
end

section
open ChachaPolyCt.Inst

open Arm64 Arm64Ct

theorem solution {prog : Program} {Outer : BitVec 64 → Prop}
    {s s' S : Bool → State} {Q Q' : (Bool → State) → Prop}
    (h30 : ∀ b, (s' b).regs.read 30 = (s b).regs.read 30) (hsp : ∀ b, (s' b).sp = (s b).sp)
    (hQ : ∀ S', Q' S' → Q S')
    (h : Arm64Ct.TReach prog (fun b => Arm64Ct.NStop Outer (s' b)) S Q') :
    Arm64Ct.TReach prog (fun b => Arm64Ct.NStop Outer (s b)) S Q := by
  apply ChachaPolyCt.Inst.treach_nstop_congr_dev <;> assumption

end
