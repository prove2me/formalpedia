-- Prove2me | solution 1 for PositivityTheory.Rg.Ming.BallA.isOpen_ballM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:13:34.429986+00:00
-- url     : https://prove2.me/submissions/8cf21519-76b5-461d-b96d-490cb54b3738

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_28.hex_e8.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_IsCompactSupport
import Theorems.hex_83.hex_6f.Thm_PositivityTheory_Rg_Ming_BallA_isOpen_cb
import Theorems.hex_b8.hex_83.Thm_PositivityTheory_Rg_Ming_BallA_ballM_eq_pi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL ValuativeRel PositivityTheory.Tls2.Ming3
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Ming PositivityTheory.Rg.Ming.BallA
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n r : ℕ}
namespace PositivityTheory.Rg.Ming.BallA
theorem _root_.solution (c : kˣ) (x₀ : Matrix (Fin n) (Fin r) k) : IsOpen (ballM c x₀) := by
  rw [ballM_eq_pi]
  exact isOpen_set_pi Set.finite_univ (fun i _ => isOpen_set_pi Set.finite_univ
    (fun l _ => isOpen_cb _ (by simp)))
end PositivityTheory.Rg.Ming.BallA
