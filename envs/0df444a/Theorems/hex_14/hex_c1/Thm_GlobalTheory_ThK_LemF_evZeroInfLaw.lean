-- Prove2me | Theorems.hex_14.hex_c1.Thm_GlobalTheory_ThK_LemF_evZeroInfLaw
-- name    : GlobalTheory.ThK.LemF.evZeroInfLaw
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T02:21:51.022148+00:00
-- url     : https://prove2.me/theorems/14c1e691-de46-5b60-9405-e58d6a79802f
-- title:
--   Lem F: ev Zero Inf Law
-- statement:
--   The Lem F construction uses the ev Zero Inf Law property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvalZeroInfiniteLawOfHyp.lean#L21-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvalZeroInfiniteLawOfHyp.lean#L21-L53

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_1a.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneSecondVariableStatement
import Definitions.hex_91.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinPartNeZero
import Definitions.hex_42.hex_68.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactUnitaryPreservesPolynomialFock
import Definitions.hex_32.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalZeroInfiniteLawOfHyp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.EvZeroInf
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LemF

theorem GlobalTheory.ThK.LemF.evZeroInfLaw : GlobalTheory.FunPr.Hypotheses₂ → EvZeroInfLaw := by sorry
