-- Prove2me | solution 1 for Formalism.MainNotions.BesselDiscreteSeries.dimVlam_pos_of_strictAnti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:51:34.429557+00:00
-- url     : https://prove2.me/submissions/f3948f36-b73b-4d71-92b2-b468cf7d4dd2

import Definitions.hex_41.hex_f1.Def_Formalism_LocalRingCardinality_SpanPowerMembership_TiesGen
import Definitions.hex_88.hex_53.Def_Formalism_LocalRingCardinality_SpanPowerMembership_SignSplitEquivInl
import Definitions.hex_97.hex_7c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_HaarDensityNeZero
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
import Definitions.hex_de.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FdCons
import Definitions.hex_03.hex_76.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_OmegaDensityUnique
import Definitions.hex_51.hex_dd.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_ProdSubLtEqFactorial
import Definitions.hex_c2.hex_f7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_PsiFor
import Definitions.hex_8a.hex_f8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_StdGapOfGapLap
import Definitions.hex_65.hex_6a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Exists
import Definitions.hex_be.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_BesselDiscreteSeries_FdegUniqG

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselDiscreteSeries
open Formalism.BasicNotions.Examples₂ Formalism.MainNotions.S
namespace Formalism.MainNotions.BesselDiscreteSeries
theorem _root_.solution {n : ℕ} {lam : Fin n → ℝ} (hlam : StrictAnti lam) :
    0 < ReciprocityTheory.ChartRestriction.DS.dimVlam lam := by
  unfold ReciprocityTheory.ChartRestriction.DS.dimVlam
  apply div_pos
  · apply Finset.prod_pos
    intro a _
    apply Finset.prod_pos
    intro b hb
    have hab : a < b := (Finset.mem_filter.mp hb).2
    exact abs_pos.mpr (sub_ne_zero.mpr (ne_of_gt (hlam hab)))
  · apply Finset.prod_pos
    intro a _
    apply Finset.prod_pos
    intro b hb
    have hab : a < b := (Finset.mem_filter.mp hb).2
    have : (a : ℕ) < b := hab
    exact sub_pos.mpr (by exact_mod_cast this)
end Formalism.MainNotions.BesselDiscreteSeries
