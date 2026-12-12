-- Prove2me | solution 2 for LovaszTriangleFree.binary_kloosterman_exact_theta_formula
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:45:26.39929+00:00
-- url     : https://prove2.me/submissions/d6e68a44-7760-41dc-b213-c5ea2cb28a89

import Definitions.hex_2b.hex_c5.Def_LovaszTriangleFree_830A0G

open LovaszTriangleFree LovaszTriangleFree.F4

theorem solution (k : Nat) (_hk : 1 ≤ k) :
    (2 ^ (k + 1) - 1) + (4 ^ k + 1) = 2 ^ k * (2 ^ k + 2) := by
  have h4all : ∀ m : Nat, 4 ^ m = 2 ^ m * 2 ^ m := by
    intro m
    induction m with
    | zero => rfl
    | succ r ih =>
      rw [Nat.pow_succ 4 r, ih, Nat.pow_succ 2 r]
      grind
  have h4 : 4 ^ k = 2 ^ k * 2 ^ k := h4all k
  have h2p : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
  have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by omega)
  rw [h4, Nat.mul_add]
  omega
