-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.right_regular_inner_preserving
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T15:25:47.697152+00:00
-- url     : https://prove2.me/submissions/53dcda7b-39cb-4eca-9635-be7c9c79e436

import Definitions.hex_02.hex_a3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_PsiDatumStatement
import Definitions.hex_ab.hex_f3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_RregRep
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_76.hex_c7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_ExistsOrthogonalProjectionInner
import Theorems.hex_20.hex_f6.Thm_ReciprocityTheory_ChartRestriction_DS_rreg_isURepOn
import Theorems.hex_ea.hex_15.Thm_ReciprocityTheory_ChartRestriction_DS_unitary_matrix_mem_set


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Lap
theorem _root_.solution (ε : Fin n → Bool) (y : Formalism.REAL.UJ ε) (u v : L2 ε) :
    ⟪rreg ε (Formalism.MainNotions.S.umat y) u, rreg ε (Formalism.MainNotions.S.umat y) v⟫_ℂ = ⟪u, v⟫_ℂ := by
  have hn : ∀ w : L2 ε, ‖rreg ε (Formalism.MainNotions.S.umat y) w‖ = ‖w‖ :=
    (rreg_isURepOn ε).2.1 _ (unitary_matrix_mem_set ε y)
  let T : L2 ε →ₗᵢ[ℂ] L2 ε := ⟨(rreg ε (Formalism.MainNotions.S.umat y)).toLinearMap, hn⟩
  exact T.inner_map_map u v
end ReciprocityTheory.ChartRestriction.DS.Lap
