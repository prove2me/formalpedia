-- Prove2me | solution 1 for syracuse_survivor_descent_outside_two_step_word_progressions
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-07T05:15:14.959095+00:00
-- url     : https://prove2.me/submissions/2ca75981-a24c-4d3b-bd42-70dd005d0634
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_86.hex_45.Def_syracuseOffsetMod
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Function.Iterate
import Definitions.hex_b6.hex_ea.Def_syracuseAffineCertificate
import Theorems.hex_0c.hex_11.Thm_syracuse_survivor_descent_of_affine_certificate
import Theorems.hex_98.hex_3f.Thm_syracuse_survivor_descent_outside_two_step_word_progressions_after_uniform_certificate_256

open Nat

set_option autoImplicit false

theorem solution (k q : ℕ)
    (hk : 4 ≤ k) (hq : 0 < q) (hodd : ¬2 ∣ q)
    (hsurvives : 2^k*q-1 ≤ ordCompl[2] (3^k*q-1))
    (hmiss : ¬∃ s b : ℕ, 0 < s ∧ 2^(k+s) < (3:ℕ)^k ∧
      2^(k+s+b) ≤ (3:ℕ)^(k+1) ∧ (3:ℕ)^(k+1) < 2^(k+s+b+1) ∧
      2^(s+b+1)+2^s+3 ≤ q ∧
      (3^(k+1)*q+2^s) % 2^(s+b+1) = 3 % 2^(s+b+1))
    (houtside : ¬(6 ≤ k ∧ (3^(k-1)*q) % 4^(2*k+1) = 1))
    (hnocert : ¬(∃ s d : ℕ, 0 < s ∧ 1+2^s < 3^k*q ∧
      let p := 2^(s+1)*4^d
      let u := (3^k*q-(1+2^s))/p
      (3^k*q) % p = (1+2^s) % p ∧ 2+2*(3^d*u) < 2^k*q))
    (hnomixed : ¬(∃ w : List ℕ, w.head? = some 1 ∧ (∃ a ∈ w, 3 ≤ a) ∧
      (∀ a : ℕ, a ∈ w → 0 < a) ∧
      let y := ordCompl[2] (3^k*q-1)
      let B := 3^w.length*y+syracuseAffineConstant w
      B % 2^(w.sum+1) = 2^w.sum ∧ B < 2^w.sum*(2^k*q-1)))
    (hnoprogression : ¬(∃ a b : ℕ, 2 ≤ a ∧ 0 < b ∧ a ≠ b ∧
      let y := ordCompl[2] (3^k*q-1)
      let P := 2^(a+b+1)
      let r := y%P
      List.ofFn (fun i : Fin 2 => (3*syracuseStep^[i.val] r+1).factorization 2) = [a,b] ∧
      syracuseStep^[2] r + 18*(y/P) < 2^k*q-1)) :
    ∃ t : ℕ, syracuseStep^[t] (ordCompl[2] (3^k*q-1)) < 2^k*q-1 := by
  cases hc : syracuseAffineCertificate 256 ((2^k*q-1) % 2 ^ 256)
  · exact syracuse_survivor_descent_outside_two_step_word_progressions_after_uniform_certificate_256 k q hk hq hodd hsurvives hmiss houtside hnocert hnomixed hnoprogression hc
  · exact syracuse_survivor_descent_of_affine_certificate 256 k q (by omega) hq hsurvives hc
