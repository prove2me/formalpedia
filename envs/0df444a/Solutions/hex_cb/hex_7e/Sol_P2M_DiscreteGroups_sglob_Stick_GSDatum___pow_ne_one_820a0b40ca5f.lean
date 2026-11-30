-- Prove2me | solution 1 for P2M_DiscreteGroups_sglob_Stick_GSDatum___pow_ne_one_820a0b40ca5f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:42:13.715226+00:00
-- url     : https://prove2.me/submissions/a482b959-fffd-4aca-b0a4-ce12d72d9b01

import Definitions.hex_37.hex_33.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickDefs
import Definitions.hex_6c.hex_cf.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickValBasic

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
theorem _root_.solution {a : ℕ} (h0 : 0 < a) (ha : a < p ^ f - 1) : D.ω ^ a ≠ 1 := by
  classical
  intro h
  obtain ⟨x, hx⟩ := IsCyclic.exists_generator (α := kˣ)
  have hord : orderOf x = p ^ f - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hx, Nat.card_eq_fintype_card, Fintype.card_units,
      D.card_eq]
  have h1 : (D.ω ^ a) (x : k) = 1 := by rw [h, MulChar.one_apply_coe]
  rw [MulChar.pow_apply_coe, ← map_pow] at h1
  have h2 : D.ι ((x : k) ^ a) = D.ι 1 := by
    rw [← D.mk_ω, h1, map_one, map_one]
  have h3 : (x : k) ^ a = 1 := D.ι.injective h2
  have h4 : x ^ a = 1 := by
    ext; simpa using h3
  have := Nat.le_of_dvd h0 (orderOf_dvd_of_pow_eq_one h4)
  omega
end DiscreteGroups.sglob.Stick.GSDatum
