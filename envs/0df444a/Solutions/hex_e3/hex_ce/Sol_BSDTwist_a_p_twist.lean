-- Prove2me | solution 1 for BSDTwist.a_p_twist
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:09:04.262969+00:00
-- url     : https://prove2.me/submissions/6507e867-833d-4a9f-9736-21ff8e4d1be1

import Mathlib.Tactic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Definitions.hex_86.hex_24.Def_BSDTwist

set_option autoImplicit true
open BSDTwist
namespace BSDTwist
theorem _root_.solution (n : ℤ) (p : ℕ) [Fact p.Prime] (hn : (n : ZMod p) ≠ 0) :
    a_p n p = quadraticChar (ZMod p) (n : ZMod p) * a_p 1 p := by
  have hcube : quadraticChar (ZMod p) ((n : ZMod p) ^ 3) = quadraticChar (ZMod p) (n : ZMod p) := by
    have h3 : (n : ZMod p) ^ 3 = (n : ZMod p) * (n : ZMod p) * (n : ZMod p) := by ring
    rw [h3, map_mul, map_mul]
    rcases quadraticChar_dichotomy hn with h | h <;> rw [h] <;> ring
  unfold a_p
  have hbij : ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - (n : ZMod p) ^ 2 * x)
      = ∑ t : ZMod p, quadraticChar (ZMod p)
          (((n : ZMod p) * t) ^ 3 - (n : ZMod p) ^ 2 * ((n : ZMod p) * t)) :=
    (Equiv.sum_comp (Equiv.mulLeft₀ (n : ZMod p) hn)
      (fun x => quadraticChar (ZMod p) (x ^ 3 - (n : ZMod p) ^ 2 * x))).symm
  rw [hbij]
  have hstep : ∀ t : ZMod p,
      quadraticChar (ZMod p) (((n : ZMod p) * t) ^ 3 - (n : ZMod p) ^ 2 * ((n : ZMod p) * t))
        = quadraticChar (ZMod p) (n : ZMod p) * quadraticChar (ZMod p) (t ^ 3 - t) := by
    intro t
    have heq : ((n : ZMod p) * t) ^ 3 - (n : ZMod p) ^ 2 * ((n : ZMod p) * t)
        = (n : ZMod p) ^ 3 * (t ^ 3 - t) := by ring
    rw [heq, map_mul, hcube]
  simp_rw [hstep]
  -- el sumatorio de la derecha es el de E_1: n = 1 hace que ↑1 ^ 2 * x sea x,
  -- cosa que `ring` no ve porque ocurre DENTRO del binder del sumatorio
  simp only [Int.cast_one, one_pow, one_mul, Finset.mul_sum, mul_neg]
end BSDTwist
