-- Prove2me | solution 1 for DiscreteGroups.sglob.DzPin.dsum_eq_of_pow_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:14:39.99514+00:00
-- url     : https://prove2.me/submissions/89e8e81f-ed69-4ea8-a27a-e77973de3173

import Mathlib
import Definitions.hex_f9.hex_31.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickValMain
import Definitions.hex_2c.hex_ef.Def_Development_DiscreteGroups_GlobalIrreducibility_DzPinA
import Theorems.hex_63.hex_43.Thm_DiscreteGroups_sglob_Stick_GSDatum_val_g
import Theorems.hex_fa.hex_f0.Thm_P2M_DiscreteGroups_sglob_Stick_GSDatum___sub_one_mem_b47e0f660816
import Theorems.hex_e6.hex_53.Thm_P2M_DiscreteGroups_sglob_Stick_GSDatum_val___sub_one_ne_zero_ae7e2bb36841


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzPin
namespace DiscreteGroups.sglob.DzPin
theorem _root_.solution {p f : ℕ} [Fact p.Prime] {k : Type*} [Field k] [Fintype k]
    [Algebra (ZMod p) k] {A : Type*} [CommRing A] [IsDedekindDomain A] {Q : HeightOneSpectrum A}
    (D : Stick.GSDatum p f k A Q) {a₁ a₂ a₃ a₄ r : ℕ} (h₁ : a₁ < p ^ f - 1) (h₂ : a₂ < p ^ f - 1)
    (h₃ : a₃ < p ^ f - 1) (h₄ : a₄ < p ^ f - 1) (hr : 0 < r)
    (h : (D.g a₁ * D.g a₂) ^ r = (D.g a₃ * D.g a₄) ^ r) :
    Stick.dsum p a₁ + Stick.dsum p a₂ = Stick.dsum p a₃ + Stick.dsum p a₄ := by
  have hv := congrArg Q.intValuation h
  simp only [map_pow, map_mul, D.val_g h₁, D.val_g h₂, D.val_g h₃, D.val_g h₄, ← pow_add,
    ← pow_mul] at hv
  have h0 : 0 < Q.intValuation (D.ζ - 1) := zero_lt_iff.2 D.val_ζ_sub_one_ne_zero
  have h1 : Q.intValuation (D.ζ - 1) < 1 := (Q.intValuation_lt_one_iff_mem _).2 D.ζ_sub_one_mem
  have := (pow_right_strictAnti₀ h0 h1).injective hv
  exact Nat.eq_of_mul_eq_mul_right hr this
end DiscreteGroups.sglob.DzPin
