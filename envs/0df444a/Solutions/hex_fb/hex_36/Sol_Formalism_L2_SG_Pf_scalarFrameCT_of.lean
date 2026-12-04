-- Prove2me | solution 1 for Formalism.L2.SG.Pf.scalarFrameCT_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T13:01:18.382741+00:00
-- url     : https://prove2.me/submissions/c652b294-c36f-4e85-8d4e-871dae4eb050

import Mathlib
import Definitions.hex_9b.hex_a7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfL
import Definitions.hex_0b.hex_fd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePf
import Theorems.hex_a6.hex_c6.Thm_Formalism_L2_SG_Pf_ScalarFramePf_gfacts_of
import Theorems.hex_2b.hex_2b.Thm_Formalism_L2_SG_Pf_ScalarFramePf_isScalarPair_lt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc
  Formalism.L2.SG.Pf.ScalarFramePf
namespace Formalism.L2.SG.Pf
theorem _root_.solution (hI : IotaStep) : ScalarFrameCT := by
  intro D Z Λ T T' F F' F'' β Tn T'n hF hl' hl'' hc' hc'' ha' ha'' hP hg' hg'' hs hsc hG' hG'' hT hT' p
  exact isScalarPair_lt Z p Λ (frame F) (frameAct (frame F') (admXi D Λ F F')⁻¹)
    (frameAct (frame F'') (admXi D Λ F F'')⁻¹) β Tn T'n
    (gfacts_of Λ F F' F'' β hF hl' hl'' hc' hc'' hP hs hsc hG' hG'' hT hT')
    (hI D Z Λ F F' F'' β hF hl' hl'' hc' hc'' ha' ha'' hP hg' hg'' hs hsc hG' hG'' hT hT' p)
end Formalism.L2.SG.Pf
