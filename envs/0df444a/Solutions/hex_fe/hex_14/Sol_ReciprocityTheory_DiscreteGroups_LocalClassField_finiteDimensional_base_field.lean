-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.finiteDimensional_base_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:17:59.813406+00:00
-- url     : https://prove2.me/submissions/656e1335-ee4d-44ca-a75e-cad0f5d31765

import Mathlib
import Definitions.hex_0e.hex_5f.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_CycDefs
import Definitions.hex_29.hex_fb.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GalBasic
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_02.hex_a8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GabLim
import Definitions.hex_81.hex_ee.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormOpen
import Definitions.hex_5b.hex_cd.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_CycFieldA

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
variable {p}
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
theorem _root_.solution : FiniteDimensional ℚ_[p] (Q0 p) := inferInstance
end ReciprocityTheory.DiscreteGroups.LocalClassField
