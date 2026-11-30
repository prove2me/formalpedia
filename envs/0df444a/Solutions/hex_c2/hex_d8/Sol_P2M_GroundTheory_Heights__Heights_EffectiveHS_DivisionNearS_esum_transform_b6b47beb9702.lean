-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_esum_transform_b6b47beb9702
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:06:42.221274+00:00
-- url     : https://prove2.me/submissions/e33b4213-5783-473f-943e-7f91c588834d

import Mathlib
import Definitions.hex_6b.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_DivisionSkodaStep
import Definitions.hex_4e.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PExtNonIntChart
import Definitions.hex_54.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PExtension
import Definitions.hex_28.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDivisionNearSLocal
import Definitions.hex_0a.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDivisionNearSChart
import Theorems.hex_df.hex_51.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_e_transform_b3ac942d1f16

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
  GroundTheory.Heights₂.Heights.HilbertSamuel
open scoped ENNReal
noncomputable section
open GroundTheory.Heights₂.Heights.EffectiveHS.DivisionNearS
variable {D : ℕ}
variable (X : EmbDatum D)
namespace GroundTheory.Heights₂.Heights.EffectiveHS.DivisionNearS
theorem _root_.solution (j c : Fin X.A.n) (x : X.U)
    (hx : x ∈ (X.A.chart j).source ∩ (X.A.chart c).source) :
    ∑ k, ‖X.e k j x‖ ^ 2 = ‖X.L.g j c x‖ ^ 2 * ∑ k, ‖X.e k c x‖ ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [e_transform X k j c x hx, norm_mul, mul_pow]
end GroundTheory.Heights₂.Heights.EffectiveHS.DivisionNearS
