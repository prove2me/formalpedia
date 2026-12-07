-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.IsRecip.conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:10:47.323205+00:00
-- url     : https://prove2.me/submissions/51f42de6-43fd-46c9-b31e-f8dc00812935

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
import Theorems.hex_e4.hex_02.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_exists_conjGK
import Theorems.hex_4b.hex_33.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_pairK_conj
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
namespace IsRecip
theorem _root_.solution (hK : FiniteDimensional ℚ_[p] K) {M : IntermediateField ℚ_[p] (PadicAlgCl p)} (hM : FiniteDimensional ℚ_[p] M) (h : K ≤ M) (σ : GK p K)
    (hM : ∀ x ∈ M, σ x ∈ M) (hL : ∀ x ∈ L, σ x ∈ L) (hL' : ∀ x ∈ L, σ⁻¹ x ∈ L) {b b' : Mˣ} (hb : ((b' : M) : PadicAlgCl p) = σ ((b : M) : PadicAlgCl p))
    {g g' : GK p M} (hg' : resGK h g' = σ * resGK h g * σ⁻¹) (hg : IsRecip p M L b g) :
    IsRecip p M L b' g' := by
  have hfd : FiniteDimensional ℚ_[p] M := by assumption
  obtain ⟨c, hcc, hc⟩ := exists_conjGK hfd h σ hM
  intro χ' hχ'
  let χ : charGrp (GK p M) := ⟨χ'.1.comp (MonoidHom.toAdditive c),
    (show IsLocallyConstant fun g : GK p M => χ'.1 (Additive.ofMul g) from χ'.2).comp_continuous hcc⟩
  have hχ : ∀ s s' : GK p M, resGK h s' = σ * resGK h s * σ⁻¹ →
      χ'.1 (Additive.ofMul s') = χ.1 (Additive.ofMul s) := fun s s' hs => by
    rw [resGK_injective h (hs.trans (hc s).symm)]; rfl
  have htriv : TrivOn p M L χ := fun s hs => by
    refine hχ' (c s) fun x hx => ?_
    show resGK h (c s) x = x
    rw [hc]
    show σ (s (σ⁻¹ x)) = x
    rw [hs _ (hL' x hx)]
    show (σ * σ⁻¹) x = x
    rw [mul_inv_cancel]; rfl
  rw [pairK_conj hK hfd h σ hM b b' hb χ χ' hχ, ← hg χ htriv]
  exact hχ g g' hg'
end IsRecip
end ReciprocityTheory.DiscreteGroups.LocalClassField
