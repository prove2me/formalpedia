-- Prove2me | solution 1 for ChachaPolyCt.Inst.ctCall_post_mono
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T11:19:22.383817+00:00
-- url     : https://prove2.me/submissions/ec19a845-b010-4585-9cdc-48731ad587ad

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

theorem ctCall_post_mono_dev {Loaded Env : State → Prop} {Kept : State → State → Prop}
    {retSites : List (BitVec 64)} {Outer : BitVec 64 → Prop} {prog : Program} {entry : BitVec 64}
    {P : Type} {Pre : P → State → Prop} {secIn : P → Secrets}
    {secOut : P → State → State → Secrets} {Post Post' : P → State → State → Prop}
    (h : Arm64Ct.CtCall Loaded Env Kept retSites Outer prog entry Pre secIn secOut Post)
    (hm : ∀ p s₀ s, Post p s₀ s → Post' p s₀ s) :
    Arm64Ct.CtCall Loaded Env Kept retSites Outer prog entry Pre secIn secOut Post' := by
  obtain ⟨hrun, hnest⟩ := h
  refine ⟨fun p s₁ s₂ h1 h2 h3 h4 h5 h6 h7 h8 h9 => ?_, hnest⟩
  obtain ⟨hr, hall⟩ := hrun p s₁ s₂ h1 h2 h3 h4 h5 h6 h7 h8 h9
  refine ⟨hr, fun s₁' s₂' tr₁ tr₂ r1 r2 => ?_⟩
  obtain ⟨he, hl1, hl2, w, hlow, ⟨k1, d1, p1⟩, ⟨k2, d2, p2⟩⟩ := hall s₁' s₂' tr₁ tr₂ r1 r2
  exact ⟨he, hl1, hl2, w, hlow, ⟨k1, d1, hm _ _ _ p1⟩, ⟨k2, d2, hm _ _ _ p2⟩⟩

/-! ## Low equivalence -/

end ChachaPolyCt.Inst

end
end

section
open ChachaPolyCt.Inst

open Arm64 Arm64Ct

theorem solution {Loaded Env : State → Prop} {Kept : State → State → Prop}
    {retSites : List (BitVec 64)} {Outer : BitVec 64 → Prop} {prog : Program} {entry : BitVec 64}
    {P : Type} {Pre : P → State → Prop} {secIn : P → Secrets}
    {secOut : P → State → State → Secrets} {Post Post' : P → State → State → Prop}
    (h : Arm64Ct.CtCall Loaded Env Kept retSites Outer prog entry Pre secIn secOut Post)
    (hm : ∀ p s₀ s, Post p s₀ s → Post' p s₀ s) :
    Arm64Ct.CtCall Loaded Env Kept retSites Outer prog entry Pre secIn secOut Post' := by
  apply ChachaPolyCt.Inst.ctCall_post_mono_dev <;> assumption

end
