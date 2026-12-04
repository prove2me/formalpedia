-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Cusp.LocB.le_mul_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:14:57.390818+00:00
-- url     : https://prove2.me/submissions/599ce236-3836-4fa1-8d21-fc5d6c9377a6

import Definitions.hex_cd.hex_7a.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_KeyThree
import Definitions.hex_31.hex_61.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_LeSuccIff
import Theorems.hex_8d.hex_24.Thm_PositivityTheory_ThKEnd_Cusp_LocB_u_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Cusp PositivityTheory.ThKEnd.Cusp.LocB
open ValuativeRel GlobalTheory.WeilM GlobalTheory.SplitFlip
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n d : ℕ} {ϖ : kˣ}
namespace PositivityTheory.ThKEnd.Cusp.LocB
theorem _root_.solution {e f : ℤ} {x y : k} (hy : valuation k y = valuation k (ϖ : k) ^ f) : Le ϖ (e + f) (x * y) ↔ Le ϖ e x := by
  unfold Le
  rw [map_mul, zpow_add₀ (u_pos ϖ).ne', hy]
  exact mul_le_mul_iff_left₀ (zpow_pos (u_pos ϖ) f)
end PositivityTheory.ThKEnd.Cusp.LocB
