-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.growthBoundInterfaceConditions
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T12:22:10.41897+00:00
-- url     : https://prove2.me/submissions/5bf44f8c-b703-40ac-b0e7-cd958923a3d1

import Definitions.hex_9c.hex_98.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity
import Definitions.hex_d2.hex_45.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_RestAssumptionsOfThreeInterfaces
import Definitions.hex_c3.hex_34.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_RestTCore
import Definitions.hex_d2.hex_d8.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColTop
import Definitions.hex_74.hex_28.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColumnPolynomialCovectorZero
import Definitions.hex_d9.hex_d5.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials
import Theorems.hex_b4.hex_c5.Thm_Formalism_MainNotions_ColumnSystems_Pf_restCols
import Theorems.hex_35.hex_9c.Thm_Formalism_MainNotions_ColumnSystems_Pf_restPre
import Theorems.hex_91.hex_d8.Thm_Formalism_MainNotions_ColumnSystems_Pf_restTCore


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
theorem _root_.solution : GrowthBoundInterfaceConditions := ⟨restCols, restPre, restTCore⟩
end Formalism.MainNotions.ColumnSystems.Pf
