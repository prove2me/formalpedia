-- Prove2me | solution 1 for P2M_DiscreteGroups_sglob_Stick_GSDatum___sub_one_mem_b47e0f660816
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:52:27.955138+00:00
-- url     : https://prove2.me/submissions/45957c95-3d59-4434-ad65-d022d9b32f51

import Definitions.hex_37.hex_33.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickDefs
import Definitions.hex_6c.hex_cf.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickValBasic
import Theorems.hex_d5.hex_ec.Thm_DiscreteGroups_sglob_Stick_associated_prime_pow
import Theorems.hex_ee.hex_c4.Thm_DiscreteGroups_sglob_Stick_GSDatum_p_mem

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
theorem _root_.solution : D.ζ - 1 ∈ Q.asIdeal := by
  have hp : p.Prime := Fact.out
  obtain ⟨u, hu⟩ := (associated_prime_pow hp D.prim)
  have h : (D.ζ - 1) ^ (p - 1) ∈ Q.asIdeal := by
    rw [← hu]
    exact Ideal.mul_mem_right _ _ (p_mem D)
  exact Q.isPrime.mem_of_pow_mem _ h
end DiscreteGroups.sglob.Stick.GSDatum
