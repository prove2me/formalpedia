-- Prove2me | solution 1 for GlobalTheory.PerfdLat.thetaPhiInv_mu
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T21:35:14.502361+00:00
-- url     : https://prove2.me/submissions/bda6f88e-de9b-4b57-bce1-2b705b3df1a4

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_8b.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveRangeOfCompEqSmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory WittVector TensorProduct
open GlobalTheory GlobalTheory.PerfdLat
open GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.PerfdLat
theorem _root_.solution (S : CycPerfd p) (n : ℕ) : thetaPhiInv S n (Sandwich.mu S.ε) = zeta S.ε n - 1 := by
  rw [thetaPhiInv_apply, ← theta_muN]
  congr 1
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, phiInv_muN]
end GlobalTheory.PerfdLat
