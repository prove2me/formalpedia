-- Prove2me | Theorems.hex_04.hex_90.Thm_GlobalTheory_SchrLocConst_locallyCompact_Fv
-- name    : GlobalTheory.SchrLocConst.locallyCompact_Fv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:50:05.335913+00:00
-- url     : https://prove2.me/theorems/04900047-4df6-5d7c-8493-eb7a74c3ec17
-- title:
--   Schr Loc Const: locally Compact Fv
-- statement:
--   The Schr Loc Const construction uses the locally Compact Fv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalOperatorIdeleConstant.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalOperatorIdeleConstant.lean#L14-L18

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOperatorIdeleConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.SchrLocConst
open scoped GlobalTheory.VacAny

theorem GlobalTheory.SchrLocConst.locallyCompact_Fv {F : Type} [Field F] [NumberField F] (v : Pl F) : LocallyCompactSpace (Fv F v) := by sorry
