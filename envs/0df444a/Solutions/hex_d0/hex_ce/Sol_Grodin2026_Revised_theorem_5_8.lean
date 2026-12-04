-- Prove2me | solution 1 for Grodin2026.Revised.theorem_5_8
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T17:02:21.680566+00:00
-- url     : https://prove2.me/submissions/909c35e0-0671-42ff-8c12-5f786c1244f4

import Definitions.hex_e1.hex_f4.Def_Grodin2026_AARADerivations

open Grodin2026.Revised in
theorem solution {Γ A : AARAType} {q : Nat} (d : AARADerivation Γ A q)
    (δ : aaraValues Γ) (p : Nat) (v : aaraValues A) (h : d.eval δ = (p, v)) :
    p + aaraPotential A v ≤ aaraPotential Γ δ + q := by
  have hl := (d.interpret.lax_comm (0, δ)).1
  change ((interpPositiveAARA A).alpha.fn (0 + (d.eval δ).1, (d.eval δ).2)).1 ≤
    (q + ((interpPositiveAARA Γ).alpha.fn (0, δ)).1) + 0 at hl
  rw [interpPositiveAARA_alpha, interpPositiveAARA_alpha, h] at hl
  simp only [Nat.zero_add, Nat.add_zero] at hl
  omega
