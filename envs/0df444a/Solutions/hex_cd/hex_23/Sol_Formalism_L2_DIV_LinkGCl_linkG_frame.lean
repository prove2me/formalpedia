-- Prove2me | solution 1 for Formalism.L2.DIV.LinkGCl.linkG_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:47:33.889663+00:00
-- url     : https://prove2.me/submissions/33c7f0ac-4cb6-457f-8c8b-8f127eeb7b9d

import Definitions.hex_97.hex_6f.Def_Formalism_LocalToGlobal_ClassOfRecordOfChoice
import Definitions.hex_a0.hex_67.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityRemainder_AdmissibleClasses_LinkGCl
import Theorems.hex_99.hex_2b.Thm_Formalism_L2_DIV_LinkGCl_linkG_closed
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_d1.hex_94.Thm_Formalism_MainNotions_G_linkG_closed
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.LinkGCl
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Pk Formalism.L2.Top3
variable {eps : ℝ}
namespace Formalism.L2.DIV.LinkGCl
theorem _root_.solution (𝒜 : FamClass) (sel : Formalism.L2.TSel 𝒜) :
    Closed (D3 3 𝒜) fun Fm _ => ∀ _ : D3 3 𝒜 Fm, Formalism.MainNotions.TuSize Fm → Formalism.MainNotions.DGamSize Fm → LinkG Fm := by
  obtain ⟨ε1, hε, H⟩ := linkG_closed 𝒜 sel
  refine ⟨ε1, hε, fun eps he hle => ?_⟩
  obtain ⟨K, hK⟩ := H eps he hle
  refine ⟨K, fun Fm CH hc => ?_⟩
  have h1 := hK Fm CH hc
  intro hl
  beta_reduce
  intro _ _ _
  exact h1 hl
end Formalism.L2.DIV.LinkGCl
