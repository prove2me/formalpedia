-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.LeafWGm_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:15:43.471329+00:00
-- url     : https://prove2.me/submissions/42faddda-357c-4d6a-900d-8432fdbcbb67

import Definitions.hex_2a.hex_fb.Def_Development_EtaleCohomology_CohomologicalPurity_LeafWEqvLPf
import Definitions.hex_6c.hex_88.Def_Development_EtaleCohomology_CohomologicalPurity_LeafWGmPf
import Theorems.hex_1f.hex_22.Thm_LateralTheory_CohomologicalPurity_Thom_ExcP_Chart_gmU_smooth
import Theorems.hex_22.hex_32.Thm_LateralTheory_CohomologicalPurity_Thom_ExcP_Chart_gmU_surj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcP LateralTheory.CohomologicalPurity.Thom.ExcP.Chart
namespace LateralTheory.CohomologicalPurity.Thom.ExcP.Chart
theorem _root_.solution : LeafWGm := fun _ _ _ _ => ⟨gmU_smooth _, gmU_surj _⟩
end LateralTheory.CohomologicalPurity.Thom.ExcP.Chart
