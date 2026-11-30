-- Prove2me | Theorems.hex_05.hex_5b.Thm_CompanionTheory_RgFd_CkM_ckModel
-- name    : CompanionTheory.RgFd.CkM.ckModel
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T16:02:18.936204+00:00
-- url     : https://prove2.me/theorems/055befab-5dfd-5b4b-83fe-6287b362145b
-- title:
--   Ck M: ck Model
-- statement:
--   The Ck M construction uses the ck Model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/FormalDegrees/ArchimedeanFormalDegrees/FormalDegreeFormula/CkModel.lean#L259-L271
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/FormalDegrees/ArchimedeanFormalDegrees/FormalDegreeFormula/CkModel.lean#L259-L271

import Definitions.hex_fc.hex_83.Def_CompanionTheory_RealGroups_FormalDegrees_ArchimedeanFormalDegrees_FormalDegreeFormula_ModelFunctionsMultiply
import Definitions.hex_c0.hex_5a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ModelTau
import Definitions.hex_df.hex_52.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Weight
import Definitions.hex_37.hex_f1.Def_CompanionTheory_RealGroups_FormalDegrees_ArchimedeanFormalDegrees_FormalDegreeFormula_CkModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped InnerProductSpace
open CompanionTheory CompanionTheory.RgFd CompanionTheory.RgFd.CkM
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 ReciprocityTheory.ChartRestriction.DS.HW
variable {n : ℕ}

theorem CompanionTheory.RgFd.CkM.ckModel : CompanionTheory.RgFd.CkModel := by sorry
