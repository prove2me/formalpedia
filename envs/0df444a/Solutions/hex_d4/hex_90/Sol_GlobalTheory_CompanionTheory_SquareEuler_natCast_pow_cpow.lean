-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SquareEuler.natCast_pow_cpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:20:42.883545+00:00
-- url     : https://prove2.me/submissions/911e9d5d-3c75-4f16-83da-cbfd553e8925

import Mathlib
import Definitions.hex_02.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasProdMoebiusConvOfNormLe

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
namespace GlobalTheory.CompanionTheory.SquareEuler
theorem _root_.solution (p e : ℕ) (s : ℂ) :
    (((p ^ e : ℕ) : ℂ)) ^ s = ((p : ℂ) ^ s) ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, Nat.cast_mul, Complex.natCast_mul_natCast_cpow, ih, pow_succ]
end GlobalTheory.CompanionTheory.SquareEuler
