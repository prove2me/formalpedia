-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.restLam_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:42:16.309558+00:00
-- url     : https://prove2.me/submissions/b314bcc2-fbe3-4759-900a-7d8851da12c9

import Definitions.hex_49.hex_16.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_LamMZero
import Definitions.hex_37.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_RestLamOf
import Theorems.hex_e1.hex_c4.Thm_Formalism_MainNotions_SelectionLemmas_Pf_restLamA_of
import Theorems.hex_f1.hex_bb.Thm_Formalism_MainNotions_SelectionLemmas_Pf_restLamInj
import Theorems.hex_71.hex_be.Thm_Formalism_MainNotions_SelectionLemmas_Pf_restLam_of_rests


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hAdm : AdmB D) (C₀ : ℝ) (hDeg : RestLamDeg C₀) : RestLam C₀ :=
  restLam_of_rests C₀ (restLamA_of D hAdm) (restLamInj C₀) hDeg
end Formalism.MainNotions.SelectionLemmas.Pf
