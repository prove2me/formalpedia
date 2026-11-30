-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AdmissibleAE_formsIn_ne_top_cb95a9d30a4b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:41:53.510077+00:00
-- url     : https://prove2.me/submissions/0fc56c69-dd38-43e6-ad50-81783c3d8c60

import Mathlib
import Definitions.hex_0a.hex_dc.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsMahler
import Definitions.hex_d6.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PAdmissibleAE
import Theorems.hex_13.hex_42.Thm_P2M_GroundTheory_Heights__Heights_AdmissibleAE_linForm_single_be165f805885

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
open MvPolynomial MeasureTheory
noncomputable section
open GroundTheory.Heights₂.Heights.AdmissibleAE
variable {n : ℕ}
namespace GroundTheory.Heights₂.Heights.AdmissibleAE
theorem _root_.solution {W : Ideal (MvPolynomial (Fin n) ℂ)} (hW : IsRelevant W) : formsIn W ≠ ⊤ := by
  obtain ⟨j, hj⟩ := hW
  intro htop
  have hmem : Pi.single j (1 : ℂ) ∈ formsIn W := htop ▸ Submodule.mem_top
  exact hj (linForm_single j ▸ hmem)
end GroundTheory.Heights₂.Heights.AdmissibleAE
