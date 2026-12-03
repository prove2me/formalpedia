-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.qK_eq_pow_fLK
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:15:12.511588+00:00
-- url     : https://prove2.me/submissions/0367d204-8d04-4677-9e15-5e2272c77994

import Theorems.hex_9d.hex_99.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_qK_eq_pow_fK
import Theorems.hex_ce.hex_cd.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_fK_eq_mul
import Definitions.hex_1b.hex_8c.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsD
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_2d.hex_38.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsE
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

theorem solution (hL : FiniteDimensional ℚ_[p] L) (h : K ≤ L) :
    qK p L = qK p K ^ fLK p K L := by
  letI := hL
  have hK : FiniteDimensional ℚ_[p] K :=
    FiniteDimensional.of_injective (IntermediateField.inclusion h).toLinearMap
      (IntermediateField.inclusion_injective h)
  rw [qK_eq_pow_fK p L hL, qK_eq_pow_fK p K hK, ← pow_mul,
    fK_eq_mul p hL h, Nat.mul_comm]
