-- Prove2me | Theorems.hex_02.hex_a7.Thm_PvsNP_PlanarFreezingSeed_finite_seed_clock_query
-- name    : PvsNP.PlanarFreezingSeed.finite_seed_clock_query
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-06T10:05:27.393854+00:00
-- url     : https://prove2.me/theorems/02a74606-680f-5e15-9d71-2b886258141d
-- title:
--   A planar one-change rule reads the exact line evolution from a finite seed
-- statement:
--   Fix a radius-one rule f on a line alphabet, a background symbol, and an initial set of marked symbols in row zero, including the origin. The set may be finite. Its unmarked coordinates represent the background. In the planar dynamics only nonnegative rows are stored, and all cells below row zero are permanently absent. A filled cell never changes. At each step an empty cell first checks if either horizontal neighbor has an initial-row mark. If so it fills with a marked background symbol. Otherwise it fills when the three cells immediately below it, at horizontal offsets minus one, zero, and one, have all filled. Its unmarked payload then equals f on those three payloads. At physical time T, prove that the origin column in row floor(T/2) is filled and has the payload given by directly evolving the corresponding line configuration for floor(T/2) steps. The cell is marked as initial-row exactly when floor(T/2) is zero.
-- source:
--   Finite-seed extension of the planar construction in Proposition 4 of Nicolas Ollinger and Guillaume Theyssier, Freezing, Bounded-Change and Convergent Cellular Automata, https://dmtcs.episciences.org/articles/9004/download#page=13.

import Mathlib

set_option autoImplicit false

theorem PvsNP.PlanarFreezingSeed.finite_seed_clock_query {A : Type} (f : A → A → A → A) (blank : A)
    (seed : ℤ → Option A) (source : ∃ a, seed 0 = some a)
    (frames : ℕ → ℕ → ℤ → Option (Bool × A))
    (initial : ∀ y x,
      frames 0 y x = if y=0 then (seed x).map (fun a => (true, a)) else none)
    (next : ∀ t y x,
      let old := frames t
      let lower := if y=0 then fun _ : ℤ => none else old (y-1)
      let isSeed := fun (cell : Option (Bool × A)) => (cell.map Prod.fst).getD false
      frames (t+1) y x = (old y x).orElse fun _ =>
        if isSeed (old y (x-1)) || isSeed (old y (x+1)) then some (true, blank)
        else do
          let l ← lower (x-1)
          let c ← lower x
          let r ← lower (x+1)
          pure (false, f l.2 c.2 r.2))
    (clock : ℕ) :
    let line : ℤ → A := Nat.rec (fun x : ℤ => (seed x).getD blank)
      (fun _ prior x => f (prior (x-1)) (prior x) (prior (x+1))) (clock/2)
    frames clock (clock/2) 0 = some (decide (clock/2=0), line 0) := by sorry
