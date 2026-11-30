-- Prove2me | solution 1 for KStar.Choice.rootDeg_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:17:41.013538+00:00
-- url     : https://prove2.me/submissions/3a281968-4c3e-4f95-947c-bb7e0ecf7191

import Definitions.hex_df.hex_36.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_HeckeCharacterChoice_LtHalfPredOfLog
import Definitions.hex_30.hex_be.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_HeckeCharacterChoice_NCField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField
namespace KStar.Choice
variable (E : Type*) [Field E] [NumberField E] {l : ℕ}
private theorem rootNu_pos_iff (hl : l.Prime) : 0 < rootNu E l ↔ l ∣ Units.torsionOrder E := by
  have := Fact.mk hl
  unfold rootNu
  rw [Nat.pos_iff_ne_zero, ne_eq, padicValNat.eq_zero_iff]
  have h1 := hl.one_lt
  have h2 := Units.torsionOrder_pos E
  constructor
  · intro h
    by_contra h'
    exact h (Or.inr (Or.inr h'))
  · rintro h (h' | h' | h')
    · omega
    · omega
    · exact h' h
end KStar.Choice
end

set_option autoImplicit false
open NumberField
open KStar KStar.Choice
variable (E : Type*) [Field E] [NumberField E] {l : ℕ}
namespace KStar.Choice
theorem _root_.solution (hl : l.Prime) :
    rootDeg E l ∣ l - 1 ∧ (rootDeg E l = 1 ↔ 0 < rootNu E l) := by
  have := Fact.mk hl
  have : NeZero l := ⟨hl.ne_zero⟩
  have : IsGalois E (CyclotomicField l E) := IsCyclotomicExtension.isGalois {l} E _
  have : FiniteDimensional E (CyclotomicField l E) :=
    IsCyclotomicExtension.finiteDimensional {l} E _
  have hz := IsCyclotomicExtension.zeta_spec l E (CyclotomicField l E)
  have hc : Nat.card (CyclotomicField l E ≃ₐ[E] CyclotomicField l E) = rootDeg E l :=
    IsGalois.card_aut_eq_finrank E _
  refine ⟨?_, ?_, ?_⟩
  · have h := Subgroup.card_dvd_of_injective _ (hz.autToPow_injective E)
    rwa [hc, Nat.card_eq_fintype_card, ZMod.card_units] at h
  · intro h
    rw [rootNu_pos_iff E hl]
    have hb : (⊥ : Subalgebra E (CyclotomicField l E)) = ⊤ :=
      Subalgebra.bot_eq_top_of_finrank_eq_one h
    have hm : IsCyclotomicExtension.zeta l E (CyclotomicField l E) ∈
        (⊥ : Subalgebra E (CyclotomicField l E)) := hb ▸ Algebra.mem_top
    obtain ⟨y, hy⟩ := Algebra.mem_bot.1 hm
    rw [← hy] at hz
    exact Units.dvd_torsionOrder_of_isPrimitiveRoot
      (hz.of_map_of_injective (algebraMap E (CyclotomicField l E)).injective)
  · intro h
    rw [rootNu_pos_iff E hl] at h
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := Units.torsion E) l h
    have h1 : IsPrimitiveRoot x l := hx ▸ IsPrimitiveRoot.orderOf x
    have h3 : IsPrimitiveRoot (x : (𝓞 E)ˣ) l :=
      h1.map_of_injective (f := (Units.torsion E).subtype) Subtype.val_injective
    have h4 : IsPrimitiveRoot ((x : (𝓞 E)ˣ) : 𝓞 E) l := IsPrimitiveRoot.coe_units_iff.mpr h3
    have h5 : IsPrimitiveRoot (algebraMap (𝓞 E) E ((x : (𝓞 E)ˣ) : 𝓞 E)) l :=
      h4.map_of_injective (RingOfIntegers.coe_injective)
    generalize algebraMap (𝓞 E) E ((x : (𝓞 E)ˣ) : 𝓞 E) = y at h5
    have h6 : IsPrimitiveRoot (algebraMap E (CyclotomicField l E) y) l :=
      h5.map_of_injective (algebraMap E (CyclotomicField l E)).injective
    rw [← hc, Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun σ τ => h6.autToPow_injective E ?_⟩, ⟨1⟩⟩
    apply Units.ext
    apply ZMod.val_injective
    apply h6.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
    rw [h6.autToPow_spec E σ, h6.autToPow_spec E τ, σ.commutes, τ.commutes]
end KStar.Choice
