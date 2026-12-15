-- Prove2me | Theorems.hex_32.hex_e8.Thm_R36Paper_Prove2Me_joint_capacity
-- name    : R36Paper.Prove2Me.joint_capacity
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-15T12:45:39.479418+00:00
-- url     : https://prove2.me/theorems/32e874bf-d324-51ae-9828-f89c2a3cabd8
-- title:
--   X2 — Joint singleton capacity is at most eight
-- statement:
--   Let L be a finite set and p,q natural-number-valued functions on L. If at most four members have p = 1 and at most four members have q = 1, the sum of the singleton incidence counts over L is at most eight. This combines the two block bounds.
-- source:
--   Wang Mite, Two Short Proofs of the Upper Bound R(3,6) ≤ 18, v1.1, https://hexagonmath.org/2612.02300v1, §4.2, X2, combined capacity, PDF p. 5 (https://mandolin.github.io/mandolin-maths-base/ramsey/r36/papers/r36-two-short-proofs-v1.1-en.pdf#page=5).

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Nat.Defs
import Definitions.hex_97.hex_a9.Def_R36Paper_Prove2Me_singletonCount

open Finset
open scoped BigOperators

namespace R36Paper.Prove2Me

theorem joint_capacity {W : Type*} (L : Finset W) (p q : W → ℕ)
    (hp : (L.filter (fun s => p s = 1)).card ≤ 4)
    (hq : (L.filter (fun s => q s = 1)).card ≤ 4) :
    ∑ s ∈ L, singletonCount (p s) (q s) ≤ 8 := by
  sorry

end R36Paper.Prove2Me
