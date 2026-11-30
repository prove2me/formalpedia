-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.fK_eq_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T07:17:48.153698+00:00
-- url     : https://prove2.me/submissions/5ed18dc6-aac1-44b7-a668-026d41ac9898

import Definitions.hex_1b.hex_8c.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsD
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_2d.hex_38.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsE
import Theorems.hex_97.hex_53.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_fK_dvd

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
theorem _root_.solution (hL : FiniteDimensional ℚ_[p] L) (h : K ≤ L) : fK p L = fLK p K L * fK p K :=
  (Nat.div_mul_cancel (fK_dvd p hL h)).symm
end ReciprocityTheory.DiscreteGroups.LocalClassField
