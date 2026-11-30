-- Prove2me | Theorems.hex_04.hex_81.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_DecInf_NE_nonneg__c9a92a7ef12b
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_DecInf_NE_nonneg__c9a92a7ef12b
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T16:05:58.038233+00:00
-- url     : https://prove2.me/theorems/04814619-cd0b-5c3b-b53b-216738ad8458
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS Dec Inf NE nonneg  c9a92a7ef12b: P2 M Reciprocity Theory Chart Restriction DS Dec Inf NE nonneg  c9a92a7ef12b
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS Dec Inf NE nonneg  c9a92a7ef12b construction uses the P2 M Reciprocity Theory Chart Restriction DS Dec Inf NE nonneg  c9a92a7ef12b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/InfinitesimalDecay/DSWSigLamCoe.lean#L42-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/InfinitesimalDecay/DSWSigLamCoe.lean#L42-L43

import Definitions.hex_2a.hex_34.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_DecBoundJ
import Definitions.hex_61.hex_5e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumEmbeddingMemHlam
import Definitions.hex_c0.hex_98.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_SumFlatMapMap
import Definitions.hex_43.hex_72.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_ExistsNearSmooth
import Definitions.hex_65.hex_86.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_KsetMulConj
import Definitions.hex_fd.hex_47.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_SigLamSmoothOfGenSub
import Definitions.hex_48.hex_7e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_DSWSigLamCoe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.DecInf
variable {n : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem P2M_ReciprocityTheory_ChartRestriction_DS_DecInf_NE_nonneg__c9a92a7ef12b {D : Submodule ℂ H} (E : Fin n → Fin n → Module.End ℂ D) (j : ℕ) (x : D) : 0 ≤ NE E j x := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«DecInf».«NE_nonneg'» := P2M_ReciprocityTheory_ChartRestriction_DS_DecInf_NE_nonneg__c9a92a7ef12b
