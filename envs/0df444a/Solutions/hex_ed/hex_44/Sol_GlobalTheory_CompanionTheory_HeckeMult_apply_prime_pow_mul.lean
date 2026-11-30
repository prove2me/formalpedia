-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HeckeMult.apply_prime_pow_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:31:11.532558+00:00
-- url     : https://prove2.me/submissions/4bdfa49a-e064-4557-9ad5-6a30ac32aa48

import Mathlib
import Definitions.hex_5b.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ApplyMulOfCoprime

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeckeMult
variable {R : Type*} [CommRing R]
namespace GlobalTheory.CompanionTheory.HeckeMult
theorem _root_.solution (a c : ℕ → R) (h1 : a 1 = 1)
    (hcop : ∀ p, p.Prime → ∀ n, 0 < n → ¬ p ∣ n → a (p * n) = a p * a n)
    (hrec : ∀ p, p.Prime → ∀ n, 0 < n → a (p * (p * n)) = a p * a (p * n) - c p * a n)
    {p n : ℕ} (hp : p.Prime) (hn : 0 < n) (hpn : ¬ p ∣ n) (j : ℕ) :
    a (p ^ j * n) = a (p ^ j) * a n := by
  induction j using Nat.twoStepInduction with
  | zero => simp [h1]
  | one => simpa using hcop p hp n hn hpn
  | more j ih0 ih1 =>
    have hpj : 0 < p ^ j := pow_pos hp.pos j
    have e1 : p ^ (j + 2) * n = p * (p * (p ^ j * n)) := by ring
    have e2 : p ^ (j + 2) = p * (p * (p ^ j * 1)) := by ring
    have e3 : p ^ (j + 1) * n = p * (p ^ j * n) := by ring
    have e4 : p ^ (j + 1) = p * (p ^ j * 1) := by ring
    have r1 := hrec p hp (p ^ j * n) (Nat.mul_pos hpj hn)
    have r2 := hrec p hp (p ^ j * 1) (by simpa using hpj)
    rw [e3] at ih1
    rw [e1, r1, ih1, ih0]
    rw [e2, r2]
    rw [← e4, mul_one]
    rw [e4, mul_one]
    ring
end GlobalTheory.CompanionTheory.HeckeMult
