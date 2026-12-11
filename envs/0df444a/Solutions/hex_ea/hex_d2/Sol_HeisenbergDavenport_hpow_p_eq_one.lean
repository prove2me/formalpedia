-- Prove2me | solution 1 for HeisenbergDavenport.hpow_p_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T15:04:46.667562+00:00
-- url     : https://prove2.me/submissions/bc085fb8-3381-4548-bf37-65c0823245a0

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9

open HeisenbergDavenport
theorem solution (k : Nat) (g : HElem) :
    HEqMod k (hpow k g (2 * k + 1)) hone := by
  have hf : ∀ n : Nat, hpow k g n = ⟨(n : Int) * g.x, (n : Int) * g.y, (n : Int) * g.a⟩ := by
    intro n
    induction n with
    | zero => simp [hpow, hone]
    | succ n ih =>
      simp only [hpow, ih, hmul, det2, HElem.mk.injEq]
      refine ⟨by grind, by grind, by grind⟩
  have hc : ((2 * k + 1 : Nat) : Int) = pInt k := by unfold pInt; omega
  unfold HEqMod hmod
  rw [hf, hc]
  simp only [hone, Int.mul_emod_right, Int.zero_emod]
