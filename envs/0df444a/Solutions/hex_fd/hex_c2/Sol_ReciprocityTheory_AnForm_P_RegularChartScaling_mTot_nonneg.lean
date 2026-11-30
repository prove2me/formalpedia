-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.RegularChartScaling.mTot_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T00:20:13.285938+00:00
-- url     : https://prove2.me/submissions/2b4cba62-5e69-48a2-a3ed-46ed39c64847

import Definitions.hex_3e.hex_6c.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartA
import Definitions.hex_2c.hex_94.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.P.RegularChartScaling
open MeasureTheory Metric Filter Topology Set
open ReciprocityTheory.AnForm.A
noncomputable section
variable {D : ℕ}
namespace ReciprocityTheory.AnForm.P.RegularChartScaling
theorem _root_.solution (S : Finset (Fin D)) (m : Fin D → ℕ) : 0 ≤ mTot S m :=
  Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
end ReciprocityTheory.AnForm.P.RegularChartScaling
