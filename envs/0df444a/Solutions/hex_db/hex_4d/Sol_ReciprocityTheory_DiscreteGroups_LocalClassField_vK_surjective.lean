-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.vK_surjective
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:52:16.282239+00:00
-- url     : https://prove2.me/submissions/b33b1f7e-25d6-4219-a06f-a56bd0d01667

import Theorems.hex_cd.hex_42.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_eK_pos
import Theorems.hex_69.hex_61.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_vOn_surjective_of_pos
import Theorems.hex_fb.hex_72.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_vK_unitOf
import Definitions.hex_a4.hex_a8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsA
import Definitions.hex_a9.hex_2b.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsB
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
variable (p : ℕ) [Fact p.Prime] (K L : IntermediateField ℚ_[p] (PadicAlgCl p))

theorem solution (hK : FiniteDimensional ℚ_[p] K) : Function.Surjective (vK p K) := by
  have he : 0 < eK p K := eK_pos p K hK
  intro z
  obtain ⟨x, hx⟩ := vOn_surjective_of_pos p K he z
  exact ⟨unitOf p K x, (vK_unitOf p K x).trans hx⟩
