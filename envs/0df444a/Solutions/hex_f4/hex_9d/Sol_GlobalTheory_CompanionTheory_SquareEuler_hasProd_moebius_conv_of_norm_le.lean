-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SquareEuler.hasProd_moebius_conv_of_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:58:13.884814+00:00
-- url     : https://prove2.me/submissions/2be8a392-9dca-464d-9340-67de2d0f39e3

import Mathlib
import Definitions.hex_02.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasProdMoebiusConvOfNormLe
import Theorems.hex_c0.hex_3e.Thm_GlobalTheory_CompanionTheory_SquareEuler_hasProd_moebius_conv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped LSeries.notation ArithmeticFunction.Moebius
open LSeries
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SquareEuler
variable {M : ℕ} (c : DirichletCharacter ℂ M) {N : ℕ → ℂ} {s : ℂ}
namespace GlobalTheory.CompanionTheory.SquareEuler
theorem _root_.solution (hN1 : N 1 = 1)
    (hNmul : ∀ {m n : ℕ}, m.Coprime n → N (m * n) = N m * N n)
    (hNle : ∀ d : ℕ, d ≠ 0 → ‖N d‖ ≤ d) (hs : 2 < s.re) :
    HasProd (fun p : Nat.Primes =>
        (∑' j : ℕ, N ((p : ℕ) ^ j) * (c p * ((p : ℕ) : ℂ) ^ (-s)) ^ j) /
          (1 + c p * ((p : ℕ) : ℂ) ^ (-s)))
      (L (↗c * ((↗μ : ℕ → ℂ) ⍟ N)) s * L ↗(c ^ 2) (2 * s)) := by
  refine hasProd_moebius_conv c hN1 hNmul (by linarith) ?_
  refine LSeriesSummable_of_le_const_mul_rpow (x := 2) hs ⟨1, fun n hn => ?_⟩
  have : (n : ℝ) ^ ((2 : ℝ) - 1) = n := by norm_num
  rw [this, one_mul]
  exact hNle n hn
end GlobalTheory.CompanionTheory.SquareEuler
