-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.pairK_zero
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:52:40.375646+00:00
-- url     : https://prove2.me/submissions/9f81d725-a020-4d18-b62a-f90436810f79

import Theorems.hex_b3.hex_6b.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_pairK_add
import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
import Definitions.hex_3e.hex_fe.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairA
import Definitions.hex_65.hex_06.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPair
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

theorem solution (a : Kˣ) : pairK p K a 0 = 0 := by
  apply add_left_cancel (a := pairK p K a 0)
  simpa only [zero_add, add_zero] using
    (pairK_add (p := p) (K := K) a 0 0).symm
