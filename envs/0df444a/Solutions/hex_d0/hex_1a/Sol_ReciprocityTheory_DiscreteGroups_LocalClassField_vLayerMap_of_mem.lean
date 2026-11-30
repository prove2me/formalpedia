-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.vLayerMap_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:38:58.064867+00:00
-- url     : https://prove2.me/submissions/05a2b731-ee2e-4ae9-937b-c62832ad7ff3

import Definitions.hex_1b.hex_8c.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsD
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_2d.hex_38.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsE
import Theorems.hex_9a.hex_2c.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_vLayerMap_spec
import Theorems.hex_c9.hex_2d.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_eK_eq_mul
import Theorems.hex_6c.hex_d2.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_vOn_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ReciprocityTheory.Coh
noncomputable section
variable (p : ℕ) [Fact p.Prime] {K L : IntermediateField ℚ_[p] (PadicAlgCl p)}
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
theorem _root_.solution (hL : FiniteDimensional ℚ_[p] L) (h : K ≤ L) [(subG p K L).Normal]
    (x : (layer p K L).V) (hx : x.1 ∈ multOf p K) :
    vLayerMap p K L x = eLK p K L * vOn p K ⟨x.1, hx⟩ := by
  apply Int.cast_injective (α := ℝ)
  rw [vLayerMap_spec p h, Int.cast_mul, vOn_spec, eK_eq_mul p hL h]
  push_cast
  ring
end ReciprocityTheory.DiscreteGroups.LocalClassField
