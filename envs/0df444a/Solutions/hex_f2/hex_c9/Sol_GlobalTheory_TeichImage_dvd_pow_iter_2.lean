-- Prove2me | solution 2 for GlobalTheory.TeichImage.dvd_pow_iter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:16:17.243944+00:00
-- url     : https://prove2.me/submissions/73a8969f-4c73-4550-9df7-f180f760f6d7

import Mathlib
import Definitions.hex_9a.hex_b8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceIffAdditiveMapsExist
import Definitions.hex_f4.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemRangeWittAlgClosureOfBoundedRingHom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.TeichImage
variable {p : ℕ} [hp : Fact p.Prime]
variable {W : Type} [CommRing W] {n : ℕ}
namespace GlobalTheory.TeichImage
theorem _root_.solution (hW : ∀ x : W, (p : W) ∣ x ^ (p ^ n) - x) (N : ℕ) (x : W) :
    (p : W) ∣ x ^ ((p ^ n) ^ N) - x := by
  induction N with
  | zero => rw [pow_zero, pow_one, sub_self]; exact dvd_zero _
  | succ N ih =>
    have e : x ^ ((p ^ n) ^ (N + 1)) = (x ^ ((p ^ n) ^ N)) ^ (p ^ n) := by
      rw [← pow_mul x ((p ^ n) ^ N) (p ^ n), ← pow_succ]
    rw [e, show (x ^ ((p ^ n) ^ N)) ^ (p ^ n) - x =
      ((x ^ ((p ^ n) ^ N)) ^ (p ^ n) - x ^ ((p ^ n) ^ N)) + (x ^ ((p ^ n) ^ N) - x) by ring]
    exact dvd_add (hW _) ih
end GlobalTheory.TeichImage
