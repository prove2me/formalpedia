-- Prove2me | Theorems.hex_15.hex_c1.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_totalDegree_bind_le_of_linear
-- name    : ReciprocityTheory.ChartRestriction.DS.TRGap.totalDegree_bind_le_of_linear
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T15:24:33.695805+00:00
-- url     : https://prove2.me/theorems/15c1e17f-d38e-50c9-8d71-e4a99c322542
-- title:
--   TRGap: total Degree bind le of linear
-- statement:
--   The TRGap construction uses the total Degree bind le of linear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/DiracSquareMemLayer.lean#L18-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/DiracSquareMemLayer.lean#L18-L31

import Definitions.hex_c4.hex_e0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PropsKfin
import Definitions.hex_38.hex_9d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_RigidityTheorems_MultOne
import Definitions.hex_76.hex_c1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_CasimirGapAtNoncompactWeight
import Definitions.hex_1f.hex_3c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_DiracSquareMemLayer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.TRGap.totalDegree_bind_le_of_linear {ι : Type*} (f : ι → MvPolynomial ι ℂ) (hf : ∀ i, (f i).totalDegree ≤ 1)
    (Q : MvPolynomial ι ℂ) : (bind₁ f Q).totalDegree ≤ Q.totalDegree := by sorry
