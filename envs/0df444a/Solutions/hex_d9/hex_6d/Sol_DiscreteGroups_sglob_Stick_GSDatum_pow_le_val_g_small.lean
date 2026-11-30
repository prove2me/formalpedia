-- Prove2me | solution 1 for DiscreteGroups.sglob.Stick.GSDatum.pow_le_val_g_small
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:35:59.987571+00:00
-- url     : https://prove2.me/submissions/b163e97b-6a14-41e5-bc27-c9901eeca6e7

import Definitions.hex_e5.hex_08.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickValOne
import Definitions.hex_fc.hex_f4.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickDigits
import Definitions.hex_d5.hex_98.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickValSub
import Theorems.hex_ea.hex_91.Thm_DiscreteGroups_sglob_Stick_GSDatum_val_mul_le
import Theorems.hex_d7.hex_d3.Thm_P2M_DiscreteGroups_sglob_Stick_GSDatum___pow_add_inv_708cbf59b14c
import Theorems.hex_53.hex_d2.Thm_P2M_DiscreteGroups_sglob_Stick_GSDatum___pow_inv_ne_one_b7ba2bd69918
import Theorems.hex_18.hex_22.Thm_DiscreteGroups_sglob_Stick_GSDatum_g_zero
import Theorems.hex_a7.hex_79.Thm_DiscreteGroups_sglob_Stick_GSDatum_val_g_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.Stick
open IsDedekindDomain
open DiscreteGroups.sglob.Stick.GSDatum
variable {p f : ℕ} [Fact p.Prime] {k : Type*} [Field k] [Fintype k] [Algebra (ZMod p) k]
  {A : Type*} [CommRing A] [IsDedekindDomain A] {Q : HeightOneSpectrum A}
  (D : GSDatum p f k A Q)
namespace DiscreteGroups.sglob.Stick.GSDatum
theorem _root_.solution {a : ℕ} (ha : a < p ^ f - 1) :
    Q.intValuation (D.ζ - 1) ^ a ≤ Q.intValuation (D.g a) := by
  induction a with
  | zero => rw [D.g_zero, pow_zero, Valuation.map_neg, map_one]
  | succ a ih =>
    have h1 : 1 < p ^ f - 1 := by omega
    have hne : (D.ω ^ a)⁻¹ * (D.ω ^ 1)⁻¹ ≠ 1 := by
      rw [← D.ω_pow_add_inv]
      exact D.ω_pow_inv_ne_one (Nat.succ_pos a) ha
    have h2 := D.val_mul_le hne
    rw [← D.ω_pow_add_inv] at h2
    have h3 : Q.intValuation (D.g a) * Q.intValuation (D.g 1) ≤ Q.intValuation (D.g (a + 1)) := h2
    rw [D.val_g_one h1] at h3
    rw [pow_succ]
    exact le_trans (mul_le_mul_left (ih (by omega)) _) h3
end DiscreteGroups.sglob.Stick.GSDatum
