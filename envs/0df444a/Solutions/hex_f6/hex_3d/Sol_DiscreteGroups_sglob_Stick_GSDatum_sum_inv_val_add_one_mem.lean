-- Prove2me | solution 1 for DiscreteGroups.sglob.Stick.GSDatum.sum_inv_val_add_one_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:00:16.22577+00:00
-- url     : https://prove2.me/submissions/9fe8bbbb-d956-4f2e-a67a-8c9022b0712f

import Definitions.hex_6c.hex_cf.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickValBasic
import Definitions.hex_e5.hex_08.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickValOne
import Theorems.hex_db.hex_b3.Thm_DiscreteGroups_sglob_Stick_sum_inv_mul_trace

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
theorem _root_.solution :
    (∑ x : k, (D.ω⁻¹) x * ((Algebra.trace (ZMod p) k x).val : A)) + 1 ∈ Q.asIdeal := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_add, map_sum, map_one]
  have h : ∀ x : k, Ideal.Quotient.mk Q.asIdeal
      ((D.ω⁻¹) x * ((Algebra.trace (ZMod p) k x).val : A)) =
      D.ι (x⁻¹ * algebraMap (ZMod p) k (Algebra.trace (ZMod p) k x)) := by
    intro x
    rw [map_mul, map_mul, MulChar.inv_apply', D.mk_ω, map_natCast]
    congr 1
    conv_rhs => rw [← ZMod.natCast_zmod_val (Algebra.trace (ZMod p) k x)]
    rw [map_natCast, map_natCast]
  simp_rw [h]
  rw [← map_sum, sum_inv_mul_trace, map_neg, map_one, neg_add_cancel]
end DiscreteGroups.sglob.Stick.GSDatum
