-- Prove2me | solution 1 for Formalism.L2.SG.RootCoordinatesIndex.frS_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:30:26.107675+00:00
-- url     : https://prove2.me/submissions/adac9ee6-21e9-474f-8fd4-878c7dd77972

import Definitions.hex_e1.hex_49.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RealFrameCoordinates
import Definitions.hex_7e.hex_40.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RootCoordinatesIndex
import Theorems.hex_ad.hex_bc.Thm_Formalism_L2_SG_RealFrameCoordinates_frS_mul_rd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RootCoordinatesIndex
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} {θ : ℝ} (C : Choice X θ) (τ : D.what₂.Tau)
namespace Formalism.L2.SG.RootCoordinatesIndex
theorem _root_.solution (D : D7) : frS D ≠ 0 := by
  intro h0
  have := Formalism.L2.SG.RealFrameCoordinates.frS_mul_rd D
  rw [h0, zero_mul] at this
  exact zero_ne_one this
end Formalism.L2.SG.RootCoordinatesIndex
