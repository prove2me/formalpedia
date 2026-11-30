-- Prove2me | solution 1 for WlocSk.NB.continuous_psiR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:55:41.987161+00:00
-- url     : https://prove2.me/submissions/bf76943e-7f8d-4a97-a644-986995904b1a

import Definitions.hex_f3.hex_98.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_DDMulApply
import Definitions.hex_3e.hex_b9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NilpotentChartRightInverse
import Theorems.hex_7f.hex_3f.Thm_WlocSk_NB_continuous_mof

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants
noncomputable section
open WlocSk WlocSk.NB
variable {k r : ℕ}
namespace WlocSk.NB
theorem _root_.solution : Continuous (psiR (k := k) (r := r)) := by
  refine continuous_pi fun a => ?_
  exact Complex.continuous_im.comp (continuous_mof.matrix_elem a a)
end WlocSk.NB
