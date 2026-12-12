-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.extendedClosedForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T13:02:30.931114+00:00
-- url     : https://prove2.me/submissions/774137d5-2713-4fdf-a329-c875c6e08dae

import Definitions.hex_9c.hex_98.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity
import Definitions.hex_d2.hex_45.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_RestAssumptionsOfThreeInterfaces
import Definitions.hex_c3.hex_34.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_RestTCore
import Definitions.hex_d2.hex_d8.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColTop
import Definitions.hex_74.hex_28.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColumnPolynomialCovectorZero
import Definitions.hex_d9.hex_d5.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials
import Theorems.hex_28.hex_5f.Thm_Formalism_MainNotions_ColumnSystems_Pf_extendedClosedForm_of_interfaceConditions
import Theorems.hex_d9.hex_f1.Thm_Formalism_MainNotions_ColumnSystems_Pf_growthBoundInterfaceConditions

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (D : Formalism.BasicNotions.D7) : ExtendedClosedForm D := extendedClosedForm_of_interfaceConditions fun _ => growthBoundInterfaceConditions
end Formalism.MainNotions.ColumnSystems.Pf
