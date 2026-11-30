-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_latVec_add_ed5c75a7edc0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:10:31.754518+00:00
-- url     : https://prove2.me/submissions/ae98a898-9b02-4b0c-b586-31eb9928684d

import Mathlib
import Definitions.hex_98.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_TorsionAverage
import Definitions.hex_0c.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PTorsAvgDescends
import Theorems.hex_e3.hex_08.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_intVec_add_f3bcaccae2d9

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
theorem _root_.solution (u₁ v₁ u₂ v₂ : Fin P.g → ℤ) :
    P.latVec (u₁ + u₂) (v₁ + v₂) = P.latVec u₁ v₁ + P.latVec u₂ v₂ := by
  simp only [latVec, intVec_add, mulVec_add]; abel
end GroundTheory.Heights₂.Heights.KeyFormula.TorsAvgDescends
