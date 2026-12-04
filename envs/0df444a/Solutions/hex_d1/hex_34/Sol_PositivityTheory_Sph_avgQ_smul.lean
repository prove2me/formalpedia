-- Prove2me | solution 1 for PositivityTheory.Sph.avgQ_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:51:08.465648+00:00
-- url     : https://prove2.me/submissions/1254b2d0-c378-4f20-840b-5fabaa478ea8

import Definitions.hex_1d.hex_fa.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunDefs
import Definitions.hex_e4.hex_b9.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunAvg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Sph
variable {Γ : Type} [Group Γ]
namespace PositivityTheory.Sph
theorem _root_.solution (H : Subgroup Γ) (c : ℂ) (f : Γ → ℂ) : avgQ H (fun x => c * f x) = c * avgQ H f := by
  unfold avgQ
  rw [← mul_finsum, mul_left_comm]
end PositivityTheory.Sph
