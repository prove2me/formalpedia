-- Prove2me | Theorems.hex_27.hex_03.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_TRGap_eval_mul_eq_bind__6608e4625e40
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_TRGap_eval_mul_eq_bind__6608e4625e40
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T15:24:05.343784+00:00
-- url     : https://prove2.me/theorems/27035718-3944-597d-8297-c6afd2dc7a27
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS TRGap eval mul eq bind  6608e4625e40: P2 M Reciprocity Theory Chart Restriction DS TRGap eval mul eq bind  6608e4625e40
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS TRGap eval mul eq bind  6608e4625e40 construction uses the P2 M Reciprocity Theory Chart Restriction DS TRGap eval mul eq bind  6608e4625e40 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/DiracSquareMemLayer.lean#L51-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/DiracSquareMemLayer.lean#L51-L59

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

theorem P2M_ReciprocityTheory_ChartRestriction_DS_TRGap_eval_mul_eq_bind__6608e4625e40 (g h : Matrix (Fin n) (Fin n) ℂ) (P : MvPolynomial (EntIdx n) ℂ) :
    eval (entVar (g * h)) P = eval (entVar h) (bind₁ (trF g) P) := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«TRGap».«eval_mul_eq_bind₁» := P2M_ReciprocityTheory_ChartRestriction_DS_TRGap_eval_mul_eq_bind__6608e4625e40
