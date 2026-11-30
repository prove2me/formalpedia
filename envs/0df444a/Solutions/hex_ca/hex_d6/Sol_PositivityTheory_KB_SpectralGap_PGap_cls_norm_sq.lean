-- Prove2me | solution 1 for PositivityTheory.KB.SpectralGap.PGap.cls_norm_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:06:52.242955+00:00
-- url     : https://prove2.me/submissions/d9af0fab-b274-4aa7-ac93-b146c60da4ed

import Definitions.hex_30.hex_2c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_AEConst
import Definitions.hex_1f.hex_f8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_MeasurableLift
import Theorems.hex_fa.hex_ec.Thm_PositivityTheory_KB_SpectralGap_PGap_cls_inner

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace Pointwise
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SpectralGap PositivityTheory.KB.SpectralGap.PGap
variable {Λ S : Type} [Group Λ] [Group S] [MeasurableSpace S] (j : Λ →* S) (B : Subgroup Λ)
  (μ : Measure S) (DB : Set S)
variable {j B μ DB}
namespace PositivityTheory.KB.SpectralGap.PGap
theorem _root_.solution {u : S → ℝ} (hu : Good j B μ DB u) :
    ‖cls j B μ DB u‖ ^ 2 = ∫ x in DB, u x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, cls_inner hu hu]
  simp only [sq]
end PositivityTheory.KB.SpectralGap.PGap
