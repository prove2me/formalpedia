-- Prove2me | solution 1 for Nishibuchi2026.no_small_wss
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T23:20:24.092617+00:00
-- url     : https://prove2.me/submissions/9a5e3ff0-34cd-4dd5-8581-5f90991c34a7

import Definitions.hex_54.hex_5f.Def_Nishibuchi2026_Defs
set_option autoImplicit false

/-!
# Nishibuchi (2026), "Infinitude of non-Wall-Sun-Sun primes": proved items

arXiv:2612.24870. Proofs written independently for this formalization.
-/

set_option autoImplicit false

open Finset Polynomial intervalIntegral

namespace Nishibuchi2026

instance fact_prime_five : Fact (Nat.Prime 5) := ⟨by norm_num⟩

theorem jacobi_five (p : ℕ) : jacobiSym (p : ℤ) 5 =
    if p % 5 = 0 then 0 else if p % 5 = 1 ∨ p % 5 = 4 then 1 else -1 := by
  rw [jacobiSym.mod_left]
  have h : ((p : ℤ) % ((5 : ℕ) : ℤ)) = ((p % 5 : ℕ) : ℤ) := by push_cast; rfl
  rw [h]
  have hlt : p % 5 < 5 := Nat.mod_lt _ (by norm_num)
  generalize p % 5 = r at hlt ⊢
  interval_cases r <;>
    (rw [← jacobiSym.legendreSym.to_jacobiSym]; unfold legendreSym; rw [quadraticChar_apply]
     unfold quadraticCharFun; decide)

theorem no_small_wss_arch (p : ℕ) (hp : p < 100) : ¬ IsWSS p := by
  rintro ⟨hpr, hd⟩
  unfold fibIndex at hd
  rw [jacobi_five] at hd
  interval_cases p <;> norm_num at hpr <;> revert hd <;> decide

end Nishibuchi2026

open Finset

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Nishibuchi2026 in
theorem solution (p : ℕ) (hp : p < 100) : ¬ IsWSS p := by
  apply Nishibuchi2026.no_small_wss_arch <;> assumption
