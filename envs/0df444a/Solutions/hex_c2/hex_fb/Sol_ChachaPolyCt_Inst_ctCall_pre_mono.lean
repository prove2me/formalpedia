-- Prove2me | solution 1 for ChachaPolyCt.Inst.ctCall_pre_mono
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T11:19:19.81666+00:00
-- url     : https://prove2.me/submissions/dfedaae3-c30a-41b8-a51b-005960ab9589

import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_49.hex_cd.Def_Arm64v080Ct_Contract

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

theorem ctCall_pre_mono_dev {Loaded Env : State → Prop} {Kept : State → State → Prop}
    {retSites : List (BitVec 64)} {Outer : BitVec 64 → Prop} {prog : Program} {entry : BitVec 64}
    {P : Type} {Pre Pre' : P → State → Prop} {secIn : P → Secrets}
    {secOut : P → State → State → Secrets} {Post : P → State → State → Prop}
    (h : Arm64Ct.CtCall Loaded Env Kept retSites Outer prog entry Pre secIn secOut Post)
    (hm : ∀ p s, Pre' p s → Pre p s) :
    Arm64Ct.CtCall Loaded Env Kept retSites Outer prog entry Pre' secIn secOut Post := by
  obtain ⟨hrun, hnest⟩ := h
  refine ⟨fun p s₁ s₂ h1 h2 h3 h4 h5 h6 h7 h8 h9 => ?_, fun p s h1 h2 h3 h4 h5 => ?_⟩
  · obtain ⟨e1, d1, a1, r1, q1⟩ := h7
    obtain ⟨e2, d2, a2, r2, q2⟩ := h8
    exact hrun p s₁ s₂ h1 h2 h3 h4 h5 h6 ⟨e1, d1, a1, r1, hm _ _ q1⟩ ⟨e2, d2, a2, r2, hm _ _ q2⟩ h9
  · obtain ⟨e1, d1, a1, r1, q1⟩ := h5
    exact hnest p s h1 h2 h3 h4 ⟨e1, d1, a1, r1, hm _ _ q1⟩

/-! ## Low equivalence -/

end ChachaPolyCt.Inst

end
end

section
open ChachaPolyCt.Inst

open Arm64 Arm64Ct

theorem solution {Loaded Env : State → Prop} {Kept : State → State → Prop}
    {retSites : List (BitVec 64)} {Outer : BitVec 64 → Prop} {prog : Program} {entry : BitVec 64}
    {P : Type} {Pre Pre' : P → State → Prop} {secIn : P → Secrets}
    {secOut : P → State → State → Secrets} {Post : P → State → State → Prop}
    (h : Arm64Ct.CtCall Loaded Env Kept retSites Outer prog entry Pre secIn secOut Post)
    (hm : ∀ p s, Pre' p s → Pre p s) :
    Arm64Ct.CtCall Loaded Env Kept retSites Outer prog entry Pre' secIn secOut Post := by
  apply ChachaPolyCt.Inst.ctCall_pre_mono_dev <;> assumption

end
