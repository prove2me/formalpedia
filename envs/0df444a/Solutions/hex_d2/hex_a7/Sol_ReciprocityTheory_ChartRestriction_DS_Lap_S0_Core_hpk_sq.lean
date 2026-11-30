-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.S0.Core.hpk_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:24:08.628073+00:00
-- url     : https://prove2.me/submissions/d30f0eb4-4c7c-4bb3-b650-83b7dbe071fd

import Definitions.hex_84.hex_ac.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_ReproCoreStatement
import Definitions.hex_99.hex_2b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_IntegralNormSqCoef
import Definitions.hex_60.hex_4e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_HpkMulVecMulVec
import Theorems.hex_82.hex_30.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_Core_hpk_mulVec_mulVec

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
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.S0 ReciprocityTheory.ChartRestriction.DS.Lap.S0.Core
open Formalism.QuantumDeterminants
variable (k r : ℕ)
namespace ReciprocityTheory.ChartRestriction.DS.Lap.S0.Core
theorem _root_.solution : Hpk k r * Hpk k r = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← Matrix.mulVec_mulVec, hpk_mulVec_mulVec, Matrix.one_mulVec]
end ReciprocityTheory.ChartRestriction.DS.Lap.S0.Core
