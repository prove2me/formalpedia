-- Prove2me | Theorems.hex_06.hex_14.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_G2_tfa_sign__6f1c684b68f6
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_G2_tfa_sign__6f1c684b68f6
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T17:15:42.529463+00:00
-- url     : https://prove2.me/theorems/06147351-55cd-50c4-9d4a-6915817804a3
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS G2 tfa sign  6f1c684b68f6: P2 M Reciprocity Theory Chart Restriction DS G2 tfa sign  6f1c684b68f6
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS G2 tfa sign  6f1c684b68f6 construction uses the P2 M Reciprocity Theory Chart Restriction DS G2 tfa sign  6f1c684b68f6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/ExceptionalGroupG2/TensorProductsG2/TraceFormula.lean#L34-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/ExceptionalGroupG2/TensorProductsG2/TraceFormula.lean#L34-L38

import Definitions.hex_e5.hex_52.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_TensorProductsG2_Decomp
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_c8.hex_3f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_TensorProductsG2_TraceFormulaA
import Definitions.hex_bb.hex_68.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_TensorProductsG2_TraceFormulaM
import Definitions.hex_8b.hex_25.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_StdGap
import Definitions.hex_c5.hex_03.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_AnyDec
import Definitions.hex_9f.hex_ff.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_DataGenSubIrred
import Definitions.hex_5c.hex_86.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_HasGelfandCharSigLam
import Definitions.hex_fb.hex_6f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_TensorProductsG2_TraceFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.G2
variable {n : ℕ}
open MeasureTheory

theorem P2M_ReciprocityTheory_ChartRestriction_DS_G2_tfa_sign__6f1c684b68f6 (ε : Fin n → Bool) (r s : Fin n) :
    (if ε s then (1 : ℂ) else -1) * adjSign ε s r = if ε r then (1 : ℂ) else -1 := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«G2».«tfa_sign'» := P2M_ReciprocityTheory_ChartRestriction_DS_G2_tfa_sign__6f1c684b68f6
