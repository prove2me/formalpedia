-- Prove2me | Theorems.hex_09.hex_47.Thm_ReciprocityTheory_ChartRestriction_TR_Weyl_sp_rep_op
-- name    : ReciprocityTheory.ChartRestriction.TR.Weyl.sp_rep_op
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:50:56.165963+00:00
-- url     : https://prove2.me/theorems/0947e0bf-e452-505e-bc12-9307d1ecf1ec
-- title:
--   Weyl: sp rep op
-- statement:
--   The Weyl construction uses the sp rep op property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/SymplecticTraces/WeylCharacters/SplitB.lean#L137-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/SymplecticTraces/WeylCharacters/SplitB.lean#L137-L139

import Definitions.hex_21.hex_c1.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_SplitA
import Definitions.hex_4a.hex_fc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ContinuousRepresentations_DerivExistsAllPosStatement
import Definitions.hex_68.hex_3c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_HasDerivAtRealOfComplex
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Definitions.hex_60.hex_9d.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_SplitB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset TensorProduct
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.TR ReciprocityTheory.ChartRestriction.TR.Weyl
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 ReciprocityTheory.ChartRestriction.DS.HW
variable {n : ℕ} {ε : Fin n → Bool} {Λ1 : Fin (cnt ε true) → ℝ} {Λ2 : Fin (cnt ε false) → ℝ}

theorem ReciprocityTheory.ChartRestriction.TR.Weyl.sp_rep_op (T1 : KType (fun _ : Fin (cnt ε true) => true) Λ1)
    (T2 : KType (fun _ : Fin (cnt ε false) => true) Λ2) (k : KG ε) :
    (sp_rep T1 T2).op k = mapL (T1.op (sp_proj ε true k)) (T2.op (sp_proj ε false k)) := by sorry
