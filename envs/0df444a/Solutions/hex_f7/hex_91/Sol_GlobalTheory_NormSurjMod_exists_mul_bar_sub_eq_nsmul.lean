-- Prove2me | solution 1 for GlobalTheory.NormSurjMod.exists_mul_bar_sub_eq_nsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:04:11.808632+00:00
-- url     : https://prove2.me/submissions/ba13104d-07a9-4e9d-ab0a-2b256f8b4cea

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_4f.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormOntoOfLeRadical
import Definitions.hex_41.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormEquationModN
import Theorems.hex_19.hex_64.Thm_GlobalTheory_NormSurjMod_host_bar_bar
import Theorems.hex_d1.hex_1d.Thm_GlobalTheory_NormSurjMod_host_base_element_add_conj
import Theorems.hex_73.hex_88.Thm_GlobalTheory_NormSurjMod_normOnto_span_nat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.NormSurjMod
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.NormSurjMod
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E) (N : ℕ),
    0 < N → ∀ u : 𝓞 E, (∃ b : 𝓞 E, H.bar u - u = N • b) → (∃ v b : 𝓞 E, u * v - 1 = N • b) →
      ∃ x b : 𝓞 E, x * H.bar x - u = N • b := by
  intro E _ _ _ H N hN u ⟨b0, hb0⟩ ⟨v, b1, hb1⟩
  have memI : ∀ y : 𝓞 E, y ∈ Ideal.span {(N : 𝓞 E)} ↔ ∃ b : 𝓞 E, y = N • b := fun y => by
    rw [Ideal.mem_span_singleton']
    constructor
    · rintro ⟨a, rfl⟩; exact ⟨a, by rw [nsmul_eq_mul, mul_comm]⟩
    · rintro ⟨a, rfl⟩; exact ⟨a, by rw [nsmul_eq_mul, mul_comm]⟩
  have hw := host_base_element_add_conj H
  have hσ := host_bar_bar H
  set u' := H.w0 * u + H.bar (H.w0 * u) with hu'
  have hfix : (H.bar : 𝓞 E →+* 𝓞 E) u' = u' := by
    show H.bar u' = u'
    rw [hu', map_add, hσ, add_comm]
  have hdiff : u' - u = H.bar H.w0 * (N • b0) := by
    rw [hu', map_mul, ← hb0]
    linear_combination u * hw
  have hunit : u' * v - 1 ∈ Ideal.span {(N : 𝓞 E)} := by
    have : u' * v - 1 = (u' - u) * v + (u * v - 1) := by ring
    rw [this, hdiff, hb1]
    refine (memI _).2 ⟨H.bar H.w0 * b0 * v + b1, ?_⟩
    simp only [nsmul_eq_mul]; ring
  obtain ⟨x, hx⟩ := normOnto_span_nat H N hN u' hfix ⟨v, hunit⟩
  obtain ⟨b, hb⟩ := (memI _).1 hx
  refine ⟨x, b + H.bar H.w0 * b0, ?_⟩
  have hx' : x * H.bar x - u' = N • b := hb
  have : x * H.bar x - u = (x * H.bar x - u') + (u' - u) := by ring
  rw [this, hx', hdiff]
  simp only [nsmul_eq_mul]; ring
end GlobalTheory.NormSurjMod
