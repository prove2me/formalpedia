-- Prove2me | solution 1 for LangtonsAnt.sideChk_soundQ
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:35:21.547803+00:00
-- url     : https://prove2.me/submissions/540ef92b-2962-4681-8729-ef0a5ade8ac4

import Definitions.hex_35.hex_f6.Def_LangtonsAnt_CheckerMany
import Theorems.hex_51.hex_70.Thm_LangtonsAnt_Block_OkQ_all_ps
import Theorems.hex_7c.hex_9f.Thm_LangtonsAnt_Perp_scaled
import Theorems.hex_ef.hex_ba.Thm_LangtonsAnt_SDrift_opp_of_oppB
import Theorems.hex_32.hex_98.Thm_LangtonsAnt_Side_opp
import Theorems.hex_68.hex_c6.Thm_LangtonsAnt_clearChkS_sound
import Theorems.hex_6e.hex_64.Thm_LangtonsAnt_perp_of_dot

/-
A checker for guards of stacks of stretches (`StretchMany.lean`).

`Checker.lean` tests the guards of one stretch and of two stretches. Here the number of stretches
is arbitrary, and two of them may have opposite directions. The function `checkL` reads the
stretches (the drift and the white interval of each, the outermost first), the black cells of the
base state and a guard (the drift of the final highway, the number of the block of the
certificate, and the rules with the numbers of their blocks), and tests every hypothesis of every
rule of `GuardedL`. Soundness (`checkL_sound`): if the function returns `true`, every member of
the family reaches the highway, whatever the numbers of periods of the stretches are.

The tests of the single rules are those of `Checker.lean`, in the form of `Lanes.lean`: for a block of
any length, and for a stretch by several periods at a time (an `SDrift`). What is new are the tests
of the mutual position of the stretches: `transpChk` (transparency), `stackedChk`, `safeChk` and
`sideChk`. Two stretches may be perpendicular, with any numbers of periods; equal, as drifts and in
the number of periods; or opposite, if both are stretches by one period.
-/

namespace LangtonsAnt

/-! ### Stretches, as the checker sees them -/

/-! ### The mutual position of two stretches -/

theorem SDrift.perp_of_perpB {a b : SDrift} (h : a.perpB b = true) : Perp a.lvl b.lvl :=
  (perp_of_dot (of_decide_eq_true h)).scaled a.p_pos b.p_pos

section

variable {q : Nat} {b : Block} {τ : State} (hb : b.OkQ q τ)

include hb

end

/-! ### The rules -/

section Rules

variable {b : Block} {τ : State} (hb : b.Ok τ) (ν : Nat → Nat) {σ : State} {As₀ : List Layer} {K : Nat}
  {bs : List Spec} {a : Spec} {inner : List Spec} {t : Int}

include hb

end Rules

/-! ### The loop -/

/-! ### Families -/

end LangtonsAnt

section
open LangtonsAnt
variable {q : Nat} {b : Block} {τ : State} (hb : b.OkQ q τ)
include hb

theorem solution {c : Spec} {d : SDrift} (h : sideChk c d b.ps b.c'.pos = true) :
    Side c.d.lvl c.s d.lvl.u q τ := by
  unfold sideChk at h
  by_cases h1 : c.d.perpB d = true
  · rw [if_pos h1] at h
    exact Side.perp (SDrift.perp_of_perpB h1) (clearChkS_sound hb h)
  · rw [if_neg h1] at h
    by_cases h2 : c.d = d
    · rw [if_pos h2, Bool.and_eq_true] at h
      subst h2
      refine Side.same (fun i hi => ?_)
      by_cases e : i = q
      · rw [e, ← hb.pos']
        exact of_decide_eq_true h.2
      · exact of_decide_eq_true (hb.all_ps h.1 i (by omega))
    · rw [if_neg h2, Bool.and_eq_true, Bool.and_eq_true] at h
      refine Side.opp (SDrift.opp_of_oppB h.1) (fun i hi => ?_)
      by_cases e : i = q
      · rw [e, ← hb.pos']
        exact of_decide_eq_true h.2.2
      · exact of_decide_eq_true (hb.all_ps h.2.1 i (by omega))

end
