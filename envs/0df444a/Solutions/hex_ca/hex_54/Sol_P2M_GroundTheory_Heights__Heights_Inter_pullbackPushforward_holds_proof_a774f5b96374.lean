-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_pullbackPushforward_holds_proof_a774f5b96374
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:17:12.521804+00:00
-- url     : https://prove2.me/submissions/c34abf2a-570c-4a91-99bb-4b858b7d2fd7

import Mathlib
import Definitions.hex_ef.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ContinuousMinorRatioLift
import Definitions.hex_66.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ImportsExtra
import Theorems.hex_86.hex_a3.Thm_P2M_GroundTheory_Heights__Heights_Inter_pullbackPushforward_holds_pullBad_null_9feb650fd945
import Theorems.hex_7b.hex_c0.Thm_P2M_GroundTheory_Heights__Heights_Inter_pullbackPushforward_holds_pullFib_finite_c2ccc63281c1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.AnForm.M
namespace GroundTheory.Heights₂.Heights.Inter
namespace pullbackPushforward_holds
theorem _root_.solution (hGen : BlockGenFinite.Statement) (hIsol : FibreIsolFinite.Statement) :
    pullbackPushforward_holds.Statement := by
  intro K _ ι _ K' _ ι' _ κ v P' J' n R Ψ hv hP' hP hΨ
  exact ⟨fun j => pullbackPushforward_holds.pullBad_null R hGen hv hP' hP Ψ hΨ j,
    fun y => pullbackPushforward_holds.pullFib_finite R hIsol hv hP' hP Ψ hΨ y⟩
end pullbackPushforward_holds
end GroundTheory.Heights₂.Heights.Inter
