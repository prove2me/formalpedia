-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.IsArtinK.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:51:58.521227+00:00
-- url     : https://prove2.me/submissions/d447aabc-9bb9-4163-b3f8-de9c3357ca38

import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
import Definitions.hex_07.hex_57.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_PairKEqZeroOfMemNormGrp
import Definitions.hex_ba.hex_d3.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_Existence
import Definitions.hex_02.hex_a8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GabLim
import Definitions.hex_81.hex_ee.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormOpen
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_9d.hex_29.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecArtin
import Theorems.hex_ac.hex_aa.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_IsArtinK_eq_on_uniformiser
import Theorems.hex_25.hex_a8.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_exists_vK_eq_one
import Theorems.hex_d1.hex_3c.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_vK_inv
import Theorems.hex_30.hex_ca.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_vK_zpow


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
namespace IsArtinK
theorem _root_.solution (hK : FiniteDimensional ℚ_[p] K) {Art Art' : Kˣ →* GKab p K} (hA : IsArtinK p K Art)
    (hA' : IsArtinK p K Art') : Art = Art' := by
  obtain ⟨π, hπ⟩ := exists_vK_eq_one p K hK
  have h0 := hA.eq_on_uniformiser hK hA' π hπ
  have hu : ∀ u : Kˣ, vK p K u = 0 → Art u = Art' u := by
    intro u hu
    have h1 := hA.eq_on_uniformiser hK hA' (π * u) (by rw [vK_mul, hπ, hu, add_zero])
    rw [map_mul, map_mul, h0] at h1
    exact mul_left_cancel h1
  ext a
  have h1 := hu ((π ^ vK p K a)⁻¹ * a) (by rw [vK_mul, vK_inv, vK_zpow, hπ]; ring)
  rw [map_mul, map_mul, map_inv, map_inv, map_zpow, map_zpow, h0] at h1
  exact mul_left_cancel h1
end IsArtinK
end ReciprocityTheory.DiscreteGroups.LocalClassField
