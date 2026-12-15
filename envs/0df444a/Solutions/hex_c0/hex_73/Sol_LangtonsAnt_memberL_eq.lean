-- Prove2me | solution 1 for LangtonsAnt.memberL_eq
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:34:29.806769+00:00
-- url     : https://prove2.me/submissions/7f64ff9e-6832-4720-b4f2-8cfe88f164db

import Definitions.hex_35.hex_f6.Def_LangtonsAnt_CheckerMany
import Theorems.hex_fc.hex_dd.Thm_LangtonsAnt_mvs_layers
import Theorems.hex_2f.hex_49.Thm_LangtonsAnt_stack_black_iff
import Theorems.hex_54.hex_44.Thm_LangtonsAnt_stack_dir
import Theorems.hex_7f.hex_6e.Thm_LangtonsAnt_stack_pos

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

/-- The stack does not move the origin if all seams are above it. -/
theorem mvs_origin : ∀ {As : List Layer}, All (fun A => A.L.lev ⟨0, 0⟩ < A.s) As → mvs As ⟨0, 0⟩ = ⟨0, 0⟩
  | [], _ => rfl
  | A :: As, h => by
    show A.mv (mvs As ⟨0, 0⟩) = ⟨0, 0⟩
    rw [mvs_origin h.2]
    exact A.mv_low h.1

end LangtonsAnt

open LangtonsAnt in
theorem solution (ν : Nat → Nat) (cs : List Spec) (cells : List Cell) (hst : Stacked (layers ν cs))
    (hw : startChk cs cells = true) : stack (layers ν cs) (ofCells cells) = memberL ν cs cells := by
  have hwhite : All (fun A => ∀ z, A.s - 4 ≤ A.L.lev z → A.L.lev z < A.s → (ofCells cells).col z = false)
      (layers ν cs) := by
    refine all_layers ν (fun a ha => ?_) hw
    rw [Bool.and_eq_true, List.all_eq_true] at ha
    intro z h1 h2
    show decide (z ∈ cells) = false
    refine decide_eq_false (fun hz => ?_)
    have h3 := ha.2 z hz
    have h4 : decide (a.s - 4 ≤ a.d.lev z ∧ a.d.lev z < a.s) = true := decide_eq_true ⟨h1, h2⟩
    rw [h4] at h3
    exact absurd h3 (by decide)
  have horigin : All (fun A => A.L.lev ⟨0, 0⟩ < A.s) (layers ν cs) := by
    refine all_layers ν (fun a ha => ?_) hw
    rw [Bool.and_eq_true] at ha
    have h5 : 5 ≤ a.s := of_decide_eq_true ha.1
    show a.d.lev ⟨0, 0⟩ < a.s
    simp [SDrift.lev, Drift.lev]
    omega
  have hmap : cells.map (moveBy ν cs) = cells.map (mvs (layers ν cs)) :=
    List.map_congr_left (fun z _ => (mvs_layers ν hst z).symm)
  apply State.ext
  · funext y
    rw [Bool.eq_iff_iff, stack_black_iff hst hwhite y]
    show (∃ z, decide (z ∈ cells) = true ∧ mvs (layers ν cs) z = y) ↔
      decide (y ∈ cells.map (moveBy ν cs)) = true
    rw [hmap, decide_eq_true_iff, List.mem_map]
    constructor
    · rintro ⟨z, hz, e⟩
      exact ⟨z, of_decide_eq_true hz, e⟩
    · rintro ⟨z, hz, e⟩
      exact ⟨z, decide_eq_true hz, e⟩
  · show (stack (layers ν cs) (ofCells cells)).pos = ⟨0, 0⟩
    rw [stack_pos]
    exact mvs_origin horigin
  · show (stack (layers ν cs) (ofCells cells)).dir = Dir.N
    rw [stack_dir]
    rfl
