-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.exists_conjGK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:53:33.305563+00:00
-- url     : https://prove2.me/submissions/3b8b1f66-e935-4e9d-b170-4ab134c9fc14

import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
import Definitions.hex_65.hex_06.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPair
import Definitions.hex_a6.hex_6f.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecUnr
import Definitions.hex_3c.hex_e8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecCyclic
import Definitions.hex_dc.hex_b6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecFunct
import Definitions.hex_02.hex_a8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GabLim
import Definitions.hex_81.hex_ee.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormOpen
import Definitions.hex_68.hex_bc.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecAbC
import Definitions.hex_96.hex_81.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecAbA
import Definitions.hex_07.hex_57.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_PairKEqZeroOfMemNormGrp
import Theorems.hex_e2.hex_25.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_stable_inv_of_stable
import Theorems.hex_8c.hex_b4.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_isClosedEmbedding_resGK
import Theorems.hex_2f.hex_af.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_range_resGK
import Theorems.hex_2d.hex_7e.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_resGK_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ReciprocityTheory.Coh Function
variable (p : ℕ) [Fact p.Prime] (K L : IntermediateField ℚ_[p] (PadicAlgCl p))
variable {p K L}
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
theorem _root_.solution {M : IntermediateField ℚ_[p] (PadicAlgCl p)} (hM : FiniteDimensional ℚ_[p] M) (h : K ≤ M) (σ : GK p K)
    (hσ : ∀ x ∈ M, σ x ∈ M) :
    ∃ c : GK p M →* GK p M, Continuous c ∧ ∀ g, resGK h (c g) = σ * resGK h g * σ⁻¹ := by
  have hinv := stable_inv_of_stable hM σ hσ
  have hex : ∀ g : GK p M, ∃ g' : GK p M, resGK h g' = σ * resGK h g * σ⁻¹ := fun g => by
    have : σ * resGK h g * σ⁻¹ ∈ (resGK h).range := by
      rw [range_resGK h]
      intro x hx
      show σ (g (σ⁻¹ x)) = x
      rw [show g (σ⁻¹ x) = σ⁻¹ x from g.commutes ⟨_, hinv x hx⟩]
      show (σ * σ⁻¹) x = x
      rw [mul_inv_cancel]; rfl
    exact this
  choose c hc using hex
  refine ⟨MonoidHom.mk' c fun a b => resGK_injective h ?_, ?_, hc⟩
  · rw [map_mul, hc, hc, hc, map_mul]; group
  · rw [(isClosedEmbedding_resGK h).isInducing.continuous_iff]
    have : (resGK h ∘ (MonoidHom.mk' c fun a b => resGK_injective h (by rw [map_mul, hc, hc, hc, map_mul]; group))) =
        fun g => σ * resGK h g * σ⁻¹ := funext hc
    rw [this]
    exact (continuous_const.mul (resGK_continuous h)).mul continuous_const
end ReciprocityTheory.DiscreteGroups.LocalClassField
