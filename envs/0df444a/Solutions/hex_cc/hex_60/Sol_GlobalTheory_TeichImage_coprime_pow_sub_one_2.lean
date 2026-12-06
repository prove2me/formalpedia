-- Prove2me | solution 2 for GlobalTheory.TeichImage.coprime_pow_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:16:16.453322+00:00
-- url     : https://prove2.me/submissions/a0a60ed9-ba3a-4f3c-b520-55fd6680c40a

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
namespace GlobalTheory.TeichImage
theorem _root_.solution {n : ℕ} (hn : 0 < n) : Nat.Coprime (p ^ n - 1) p := by
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp.out]
  intro h
  have h1 : p ∣ p ^ n := dvd_pow_self p hn.ne'
  have h2 : 1 ≤ p ^ n := Nat.one_le_pow _ _ hp.out.pos
  have h3 : p ∣ p ^ n - (p ^ n - 1) := Nat.dvd_sub h1 h
  rw [show p ^ n - (p ^ n - 1) = 1 by omega] at h3
  exact hp.out.one_lt.ne' (Nat.dvd_one.1 h3)
end GlobalTheory.TeichImage
