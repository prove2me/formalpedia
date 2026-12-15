-- Prove2me | solution 1 for Kloosterman.kloosterman_zero_right
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:19:01.492083+00:00
-- url     : https://prove2.me/submissions/e74ef5ec-2ad1-4924-9489-52b8f317bbc7

import Mathlib
import Definitions.hex_7b.hex_36.Def_KL_Basic

section
open Finset

namespace Kloosterman

variable {q : ℕ} [NeZero q]

/-- Orthogonality: `∑_{i mod q} e(i t/q)` is `q` if `t = 0` and `0` otherwise. -/
theorem sum_stdAddChar_mul (t : ZMod q) :
    ∑ i : ZMod q, ZMod.stdAddChar (i * t) = if t = 0 then (q : ℂ) else 0 := by
  simp_rw [mul_comm _ t]
  split_ifs with h
  · simp [h, ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q h)

end Kloosterman
end

open Finset
open Kloosterman
variable {q : ℕ} [NeZero q]
theorem solution {p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) :
    kloosterman a 0 = -1 := by
  have h := sum_stdAddChar_mul (q := p) a
  rw [if_neg ha] at h
  have hs : ∑ x : (ZMod p)ˣ, ZMod.stdAddChar (a * (x : ZMod p)) =
      ∑ i : ZMod p, if i = 0 then (0 : ℂ) else ZMod.stdAddChar (a * i) := by
    refine Fintype.sum_of_injective (fun x : (ZMod p)ˣ ↦ (x : ZMod p)) Units.val_injective _ _
      (fun i hi ↦ ?_) fun x ↦ ?_
    · have : i = 0 := by
        by_contra h0
        exact hi ⟨Units.mk0 i h0, rfl⟩
      simp [this]
    · simp
  have h1 : ∑ i : ZMod p, (if i = 0 then (0 : ℂ) else ZMod.stdAddChar (a * i)) =
      ∑ i : ZMod p, ZMod.stdAddChar (i * a) - 1 := by
    have : ∀ i : ZMod p, (if i = 0 then (0 : ℂ) else ZMod.stdAddChar (a * i)) =
        ZMod.stdAddChar (i * a) - if i = 0 then 1 else 0 := by
      intro i
      split_ifs with hi
      · simp [hi]
      · simp [mul_comm]
    simp_rw [this, sum_sub_distrib, sum_ite_eq', mem_univ, if_true]
  simp only [kloosterman, zero_mul, add_zero]
  rw [hs, h1, h, zero_sub]
