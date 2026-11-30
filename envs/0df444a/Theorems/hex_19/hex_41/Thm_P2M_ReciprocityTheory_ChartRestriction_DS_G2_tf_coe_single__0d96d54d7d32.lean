-- Prove2me | Theorems.hex_19.hex_41.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_G2_tf_coe_single__0d96d54d7d32
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_G2_tf_coe_single__0d96d54d7d32
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T17:09:53.458743+00:00
-- url     : https://prove2.me/theorems/19414c75-27bd-5089-9d54-03275747ed63
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS G2 tf coe single  0d96d54d7d32: P2 M Reciprocity Theory Chart Restriction DS G2 tf coe single  0d96d54d7d32
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS G2 tf coe single  0d96d54d7d32 construction uses the P2 M Reciprocity Theory Chart Restriction DS G2 tf coe single  0d96d54d7d32 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/ExceptionalGroupG2/TensorProductsG2/TraceFormulaF.lean#L93-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/ExceptionalGroupG2/TensorProductsG2/TraceFormulaF.lean#L93-L98

import Definitions.hex_5e.hex_6e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_TensorProductsG2_TraceFormulaB
import Definitions.hex_33.hex_5f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_TensorProductsG2_TraceFormulaD
import Definitions.hex_22.hex_04.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_TensorProductsG2_TraceFormulaE
import Definitions.hex_aa.hex_63.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_TensorProductsG2_TraceFormulaG
import Definitions.hex_8b.hex_25.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_StdGap
import Definitions.hex_c5.hex_03.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_AnyDec
import Definitions.hex_9f.hex_ff.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_DataGenSubIrred
import Definitions.hex_5c.hex_86.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_HasGelfandCharSigLam
import Definitions.hex_40.hex_ca.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_TensorProductsG2_TraceFormulaF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.G2
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem P2M_ReciprocityTheory_ChartRestriction_DS_G2_tf_coe_single__0d96d54d7d32 {D : Submodule ℂ H} (c : Fin n) (y : D) :
    (fun i => (((Pi.single c y : Fin n → D) i : D) : H)) = Pi.single c (y : H) := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«G2».«tf_coe_single'» := P2M_ReciprocityTheory_ChartRestriction_DS_G2_tf_coe_single__0d96d54d7d32
