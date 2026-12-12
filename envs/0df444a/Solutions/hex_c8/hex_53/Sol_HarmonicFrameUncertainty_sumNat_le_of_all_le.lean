-- Prove2me | solution 1 for HarmonicFrameUncertainty.sumNat_le_of_all_le
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:44:37.157348+00:00
-- url     : https://prove2.me/submissions/b6e99aac-4a68-44a4-a052-eb2233f41791

import Definitions.hex_15.hex_d4.Def_HarmonicFrameUncertaintyCore_95V8TT

open HarmonicFrameUncertainty

theorem solution (m : Nat) :
    ∀ xs : List Nat, (∀ x ∈ xs, x ≤ m) → sumNat xs ≤ xs.length * m
  | [], _ => by simp [sumNat]
  | a :: tl, hall => by
    have ha : a ≤ m := hall a (List.Mem.head tl)
    have htl := solution m tl (fun x hx => hall x (List.Mem.tail a hx))
    simp only [List.length_cons, sumNat, Nat.add_mul, Nat.one_mul]
    omega
