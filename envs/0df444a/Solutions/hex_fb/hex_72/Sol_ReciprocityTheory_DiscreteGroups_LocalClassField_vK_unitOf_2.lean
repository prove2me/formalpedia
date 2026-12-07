-- Prove2me | solution 2 for ReciprocityTheory.DiscreteGroups.LocalClassField.vK_unitOf
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:29:10.863032+00:00
-- url     : https://prove2.me/submissions/a46c3357-e1be-4381-a606-ddbbc95f3b4b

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
theorem solution (x : multOf p K) : vK p K (unitOf p K x) = vOn p K x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
