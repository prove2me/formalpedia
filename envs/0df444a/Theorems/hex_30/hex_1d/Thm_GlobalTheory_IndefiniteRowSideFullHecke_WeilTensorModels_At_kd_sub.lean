-- Prove2me | Theorems.hex_30.hex_1d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WeilTensorModels_At_kd_sub
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.At.kd_sub
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T03:27:13.222495+00:00
-- url     : https://prove2.me/theorems/301ddbb0-eaaf-5259-abee-e514921bed12
-- title:
--   At: kd sub
-- statement:
--   The At construction uses the kd sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocallyConstantCoinvariants/KdMulRight.lean#L47-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocallyConstantCoinvariants/KdMulRight.lean#L47-L48

import Definitions.hex_f5.hex_e8.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDictDef
import Definitions.hex_66.hex_42.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_KdMulRight
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open PositivityTheory PositivityTheory.KCo
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SplitFlip Matrix
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {F : Type} [Field F] [NumberField F] {v : Pl F}

theorem GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.At.kd_sub {M : Type} [AddCommGroup M] [Module (AF F) M] {z z' : M} (h : At (evFin F v) z) (h' : At (evFin F v) z') :
    At (evFin F v) (z - z') := by sorry
