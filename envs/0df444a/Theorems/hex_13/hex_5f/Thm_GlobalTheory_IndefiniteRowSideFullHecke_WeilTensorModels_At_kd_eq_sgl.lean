-- Prove2me | Theorems.hex_13.hex_5f.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WeilTensorModels_At_kd_eq_sgl
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.At.kd_eq_sgl
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T10:25:06.800962+00:00
-- url     : https://prove2.me/theorems/135f6525-20b8-5243-966a-9a6704479e98
-- title:
--   At: kd eq sgl
-- statement:
--   The At construction uses the kd eq sgl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocallyConstantCoinvariants/KdMulRight.lean#L38-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocallyConstantCoinvariants/KdMulRight.lean#L38-L39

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

theorem GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.At.kd_eq_sgl {z : AF F} (h : At (evFin F v) z) : z = sgl v (evFin F v z) := by sorry
