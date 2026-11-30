-- Prove2me | solution 1 for P2M_ReciprocityTheory_ChartRestriction_DS_Lap_Base_StandardBasisEmbedding_measurable_lmulM__7705ac3ad168
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T14:34:36.600259+00:00
-- url     : https://prove2.me/submissions/1ac8977f-9ebc-47cb-9007-85ebfe811695

import Definitions.hex_76.hex_d7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_UnitaryHaarColumns
import Definitions.hex_57.hex_6b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_IsCompactUnitaryMat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.Base ReciprocityTheory.ChartRestriction.DS.Lap.Base.StandardBasisEmbedding
open Formalism.QuantumDeterminants
variable {k r : ℕ}
attribute [local instance] measUG
attribute [local instance] borelUG
attribute [local instance] compactUG
namespace ReciprocityTheory.ChartRestriction.DS.Lap.Base.StandardBasisEmbedding
theorem _root_.solution (s : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) :
    Measurable (lmulM (k := k) (r := r) s) := by
  have hc : Continuous (lmulM (k := k) (r := r) s) := by
    unfold lmulM
    exact continuous_const.matrix_mul continuous_id
  exact hc.measurable
end ReciprocityTheory.ChartRestriction.DS.Lap.Base.StandardBasisEmbedding
