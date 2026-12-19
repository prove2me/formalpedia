-- Prove2me | solution 1 for GlobalTheory.T.theoremE_corollaryA_closing_all_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T08:24:00.735184+00:00
-- url     : https://prove2.me/submissions/4a57e148-ec3a-436f-936f-077f73695c42

import Mathlib
import Definitions.hex_06.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TheoremECorollaryAClosingAllData
import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_cb.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TheoremECorollaryAClosingAllDataStatement
import Theorems.hex_6e.hex_9c.Thm_GlobalTheory_Cyc_Cont_Bd_apply
import Theorems.hex_a5.hex_43.Thm_GlobalTheory_ThmECorA_closing


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.BlochKatoLocal → Formalism.GaloisCohomology.LocalTateDualityK → Formalism.GaloisCohomology.LocalEulerCharK → ∃ C₀ : ℝ, ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F), WachCoordinates.Conclusion1 D 800 ∧ ∀ C₂ : ℝ, C₀ ≤ C₂ → WachCoordinates.Conclusion2 D C₂ := by
  first | exact @GlobalTheory.ThmECorA.closing | exact GlobalTheory.ThmECorA.closing | (intros; apply GlobalTheory.ThmECorA.closing <;> assumption)
end _root_.GlobalTheory.T
