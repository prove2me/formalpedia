-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_latVec_smul_3c618168d1a7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:06:30.742486+00:00
-- url     : https://prove2.me/submissions/613ccbae-51ee-4cb5-a31f-8fc6afba616b

import Mathlib
import Definitions.hex_98.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_TorsionAverage
import Definitions.hex_0c.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PTorsAvgDescends
import Theorems.hex_81.hex_91.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_intVec_smul_ca4139fdb5ff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.KeyFormula
open Complex Matrix
noncomputable section
open GroundTheory.Heights₂.Heights.KeyFormula.TorsAvgDescends
open RigSymForm
variable (P : RigSymForm ℂ)
namespace GroundTheory.Heights₂.Heights.KeyFormula.TorsAvgDescends
theorem _root_.solution (m : ℕ) (u v : Fin P.g → ℤ) :
    P.latVec ((m : ℤ) • u) ((m : ℤ) • v) = (m : ℂ) • P.latVec u v := by
  simp only [latVec, intVec_smul, mulVec_smul, smul_add]
end GroundTheory.Heights₂.Heights.KeyFormula.TorsAvgDescends
