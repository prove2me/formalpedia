-- Prove2me | solution 2 for ReciprocityTheory.DiscreteGroups.LocalClassField.qK_eq_pow_fLK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T05:30:20.061275+00:00
-- url     : https://prove2.me/submissions/4e07fed9-cde2-4726-af25-7d7aaf448c44

import Definitions.hex_1b.hex_8c.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsD
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_2d.hex_38.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsE
import Theorems.hex_ce.hex_cd.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_fK_eq_mul
import Theorems.hex_aa.hex_65.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_finDim_of_le
import Theorems.hex_9d.hex_99.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_qK_eq_pow_fK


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
theorem _root_.solution (hL : FiniteDimensional ℚ_[p] L) (h : K ≤ L) : qK p L = qK p K ^ fLK p K L := by
  rw [qK_eq_pow_fK p L hL, qK_eq_pow_fK p K (finDim_of_le p hL h), ← pow_mul, fK_eq_mul p hL h, mul_comm]
end ReciprocityTheory.DiscreteGroups.LocalClassField
