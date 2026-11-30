-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.bc_pow_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:50:00.773675+00:00
-- url     : https://prove2.me/submissions/ce99aff8-4a19-465b-88b1-6b3b3d7d48d3

import Definitions.hex_f4.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDefs
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_53.hex_b6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBeConvA
import Theorems.hex_4e.hex_34.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_bc_gN_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Mult1
theorem _root_.solution {A : ℝ} (hA : A ≠ 0) : bcPow A ((0 : Mat k r) : Mt k r) = 0 := by
  show ENNReal.ofReal (gN (0 : Mat k r) ^ (-A)) = 0
  rw [bc_gN_zero, Real.zero_rpow (neg_ne_zero.mpr hA), ENNReal.ofReal_zero]
end ReciprocityTheory.ChartRestriction.DS.Mult1
