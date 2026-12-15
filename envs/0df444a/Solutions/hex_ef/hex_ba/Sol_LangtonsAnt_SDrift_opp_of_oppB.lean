-- Prove2me | solution 1 for LangtonsAnt.SDrift.opp_of_oppB
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:31:05.074396+00:00
-- url     : https://prove2.me/submissions/e0cfe261-da39-474d-8d15-fbd5823aa4b7

import Definitions.hex_35.hex_f6.Def_LangtonsAnt_CheckerMany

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

theorem opp_of_neg {d₁ d₂ : Drift} (h : d₂.e1 = -d₁.e1 ∧ d₂.e2 = -d₁.e2) : Opp d₁.lvl d₂.lvl := by
  constructor
  intro z
  show d₂.lev z = -d₁.lev z
  unfold Drift.lev
  rw [h.1, h.2]
  rcases d₁.e1_sign with e | e <;> rcases d₁.e2_sign with f | f <;> rw [e, f] <;> omega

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

open LangtonsAnt in
theorem solution {a b : SDrift} (h : a.oppB b = true) : Opp a.lvl b.lvl := by
  unfold SDrift.oppB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have e := (opp_of_neg (of_decide_eq_true h1)).lev
  have ha : a.m = 0 := of_decide_eq_true h2
  have hb : b.m = 0 := of_decide_eq_true h3
  constructor
  intro z
  show b.d.lev z / ((b.m + 1 : Nat) : Int) = -(a.d.lev z / ((a.m + 1 : Nat) : Int))
  rw [ha, hb]
  have := e z
  simp only [Drift.lvl_lev] at this
  simp [this]
