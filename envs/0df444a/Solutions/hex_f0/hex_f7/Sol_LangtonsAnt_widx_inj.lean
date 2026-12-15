-- Prove2me | solution 1 for LangtonsAnt.widx_inj
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:31:29.721124+00:00
-- url     : https://prove2.me/submissions/d454e4fb-05dd-477d-9b38-bad51275d301

import Definitions.hex_23.hex_36.Def_LangtonsAnt_Fast

open LangtonsAnt in
theorem solution {o z p : Cell} {i j : Nat} (hz : widx o z = some j) (hp : widx o p = some i) :
    i = j ↔ z = p := by
  unfold widx at hz hp
  by_cases h1 : o.x ≤ z.x ∧ z.x < o.x + 512 ∧ o.y ≤ z.y ∧ z.y < o.y + 512
  · by_cases h2 : o.x ≤ p.x ∧ p.x < o.x + 512 ∧ o.y ≤ p.y ∧ p.y < o.y + 512
    · rw [if_pos h1] at hz
      rw [if_pos h2] at hp
      have e1 := Option.some.inj hz
      have e2 := Option.some.inj hp
      constructor
      · intro e
        apply Cell.ext <;> omega
      · intro e
        subst e
        omega
    · rw [if_neg h2] at hp
      cases hp
  · rw [if_neg h1] at hz
    cases hz
