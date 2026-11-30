-- Prove2me | Theorems.hex_26.hex_a5.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_eval_trF
-- name    : ReciprocityTheory.ChartRestriction.DS.TRGap.eval_trF
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T15:23:36.632731+00:00
-- url     : https://prove2.me/theorems/26a52357-0cb4-51f8-8a84-0eec0323c1d5
-- title:
--   TRGap: eval tr F
-- statement:
--   The TRGap construction uses the eval tr F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/DiracSquareMemLayer.lean#L45-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/DiracSquareMemLayer.lean#L45-L49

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

theorem ReciprocityTheory.ChartRestriction.DS.TRGap.eval_trF (g h : Matrix (Fin n) (Fin n) ℂ) (i : EntIdx n) :
    eval (entVar h) (trF g i) = entVar (g * h) i := by sorry
