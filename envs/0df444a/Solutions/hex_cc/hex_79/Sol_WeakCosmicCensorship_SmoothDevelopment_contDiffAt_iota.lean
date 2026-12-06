-- Prove2me | solution 1 for WeakCosmicCensorship.SmoothDevelopment.contDiffAt_iota
-- status  : ACCEPTED   (prove)
-- author  : @BishopWolf
-- created : 2026-12-06T01:58:46.45897+00:00
-- url     : https://prove2.me/submissions/179ccc62-18c3-4e1f-b6ac-5fb0da85f74a

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime
import Definitions.hex_e7.hex_42.Def_WCC_SmoothDevelopment

open Set StrongCosmicCensorship
open WeakCosmicCensorship

/-- The embedding of a smooth development is `C²`. -/
theorem solution {h k : Field3} (D : SmoothDevelopment h k) (x : Coords3) :
    ContDiffAt ℝ 2 D.ι x := by
  have h2 : ContDiff ℝ (2 : ℕ∞) D.ι := D.ι_smooth.of_le (WithTop.coe_le_coe.mpr le_top)
  exact h2.contDiffAt
