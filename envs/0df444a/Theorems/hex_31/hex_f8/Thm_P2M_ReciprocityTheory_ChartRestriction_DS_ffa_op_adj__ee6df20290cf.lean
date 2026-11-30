-- Prove2me | Theorems.hex_31.hex_f8.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_ffa_op_adj__ee6df20290cf
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_ffa_op_adj__ee6df20290cf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T15:58:43.604136+00:00
-- url     : https://prove2.me/theorems/31f83e9e-d07f-54ce-9bb8-e87ba6eaec1e
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS ffa op adj  ee6df20290cf: P2 M Reciprocity Theory Chart Restriction DS ffa op adj  ee6df20290cf
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS ffa op adj  ee6df20290cf construction uses the P2 M Reciprocity Theory Chart Restriction DS ffa op adj  ee6df20290cf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/FormulaFA.lean#L242-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/FormulaFA.lean#L242-L244

import Definitions.hex_61.hex_5e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumEmbeddingMemHlam
import Definitions.hex_1a.hex_93.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumInj
import Definitions.hex_29.hex_7b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumIrr
import Definitions.hex_ab.hex_f3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_RregRep
import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_94.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_KSchur
import Definitions.hex_bb.hex_d4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_KFacts
import Definitions.hex_7f.hex_57.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_RigidityTheorems_IsInLieAlgebraISmulAddConjTranspose
import Definitions.hex_7f.hex_ec.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_FormulaFA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory Filter Topology
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool}
variable {Λ : Fin n → ℝ}

theorem P2M_ReciprocityTheory_ChartRestriction_DS_ffa_op_adj__ee6df20290cf (T : S7.KType ε Λ) (k : S7.KG ε) (x y : T.V) :
    inner ℂ x (T.op k y) = inner ℂ (T.op k⁻¹ x) y := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«ffa_op_adj'» := P2M_ReciprocityTheory_ChartRestriction_DS_ffa_op_adj__ee6df20290cf
