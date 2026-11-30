-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_CanonicalFiltration_normDegree_sup_inf_3bcc7279bdfa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:08:28.797576+00:00
-- url     : https://prove2.me/submissions/ba13998f-a7dd-43fe-90ae-9fb8a4e2f8e8

import Mathlib
import Definitions.hex_15.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_Slopes
import Definitions.hex_f0.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_Slopes_StatementsSupInf
import Definitions.hex_fd.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_Slopes_PCanonicalFiltration

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.CanonicalFiltration
variable {K : Type} [Field K] [NumberField K] (E : HermitianBundle.{0} K)
namespace GroundTheory.Heights₂.Heights.CanonicalFiltration
theorem _root_.solution (hsub : DegreeSupInf.Statement) (A B : Submodule (𝓞 K) E.carrier) :
    E.normDegree A + E.normDegree B ≤ E.normDegree (A ⊔ B) + E.normDegree (A ⊓ B) := by
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  simp only [HermitianBundle.normDegree]
  rw [← add_div, ← add_div]
  exact div_le_div_of_nonneg_right (hsub K E A B) hd.le
end GroundTheory.Heights₂.Heights.CanonicalFiltration
