-- Prove2me | solution 1 for CompanionTheory.WaveGrid.qw_re_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T09:38:02.923496+00:00
-- url     : https://prove2.me/submissions/d73d929e-ede7-46b5-9189-a6d7c20c0dac

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_63.hex_8c.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_QwBound
import Theorems.hex_a0.hex_a2.Thm_CompanionTheory_WaveGrid_qw_re_ge

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.WaveGrid
open Formalism.FourierDecayAlt
namespace CompanionTheory.WaveGrid
theorem _root_.solution (P : M.Par) (w : List C.Letter) (y : ℝ) (hq : 0 < I.qpoly P.k P.T P.T' P.u P.u' y)
    (h : ∀ l ∈ w, 4 ≤ |y - l.2|) : 0 < (Wd.qw (M.qC P) (D.positionted w) (y : ℂ)).re :=
  lt_of_lt_of_le (by positivity) (qw_re_ge P w y hq.le h)
end CompanionTheory.WaveGrid
