-- Prove2me | solution 1 for TapeMulV2.newtonIsqrtAux_correct
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:04:57.493509+00:00
-- url     : https://prove2.me/submissions/7ea98416-ffc2-4169-a8bc-95a61d5b4f03

import Definitions.hex_3f.hex_f6.Def_TapeMultiplicationV2_927T02
import Theorems.hex_23.hex_69.Thm_TapeMulV2_newtonStep_ge_isqrt
import Theorems.hex_28.hex_3c.Thm_TapeMulV2_newtonStep_ge_self_iff

open TapeMulV2 TapeMulV2.DyadicVec TapeMulV2.DyadicMat DyadicVec DyadicMat

theorem solution (N s : Nat) (hN : 1 ≤ N) (hs : 0 < s)
    (hupper : ∀ r : Nat, r * r ≤ N → r ≤ s) :
    let r := newtonIsqrtAux N s
    r * r ≤ N ∧ N < (r + 1) * (r + 1) := by
  unfold newtonIsqrtAux
  simp only [hs, dite_true]
  by_cases hlt : newtonStep N s < s
  · simp only [hlt, dite_true]
    have h1 : 1 * 1 ≤ N := by omega
    have hs'_pos : 0 < newtonStep N s :=
      Nat.lt_of_lt_of_le (by decide) (newtonStep_ge_isqrt N s 1 hs h1)
    exact solution N (newtonStep N s) hN hs'_pos
      (fun r hr => newtonStep_ge_isqrt N s r hs hr)
  · simp only [hlt, dite_false]
    have hle : s ≤ newtonStep N s := Nat.le_of_not_lt hlt
    have hsq : s * s ≤ N := (newtonStep_ge_self_iff N s hs).mp hle
    have hnext : N < (s + 1) * (s + 1) := by
      match Nat.lt_or_ge N ((s + 1) * (s + 1)) with
      | Or.inl h => exact h
      | Or.inr hge =>
          have h2 := hupper (s + 1) hge
          omega
    exact ⟨hsq, hnext⟩
termination_by s
