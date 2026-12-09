-- Prove2me | solution 1 for ChamberDagSignCore.walk_potential_gain
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:51:24.185783+00:00
-- url     : https://prove2.me/submissions/74e125da-6286-4e43-be7a-71b3a45de75f

import Definitions.hex_59.hex_a2.Def_ChamberDagSignCore_96DTVT

open ChamberDagSignCore

theorem solution {V : Type} (E : V → V → Prop) (Phi : V → Int)
    (hmono : ∀ u v : V, E u v → Phi u < Phi v) :
    ∀ (k : Nat) (u v : V), DirWalk E k u v → Phi u + (k : Int) ≤ Phi v := by
  intro k
  induction k with
  | zero =>
    intro u v hw
    cases hw
    omega
  | succ k ih =>
    intro u v hw
    cases hw with
    | cons hstep hrest =>
      have h1 := hmono _ _ hstep
      have h2 := ih _ _ hrest
      omega
