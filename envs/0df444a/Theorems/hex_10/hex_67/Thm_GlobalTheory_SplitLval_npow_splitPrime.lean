-- Prove2me | Theorems.hex_10.hex_67.Thm_GlobalTheory_SplitLval_npow_splitPrime
-- name    : GlobalTheory.SplitLval.npow_splitPrime
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:03:05.682365+00:00
-- url     : https://prove2.me/theorems/106783bc-bbf4-5cf2-832d-c32b3b0465de
-- title:
--   Split Lval: npow split Prime
-- statement:
--   The Split Lval construction uses the npow split Prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalLFactorUnramifiedCharacter.lean#L44-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalLFactorUnramifiedCharacter.lean#L44-L45

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_32.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NonemptyAlgHomOfNotIsField
import Definitions.hex_3b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSplitChartSplitChart
import Definitions.hex_e1.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearBarModelUnitaryAction
import Definitions.hex_25.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalLFactorUnramifiedCharacter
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot
open Formalism.L2.Host (aboveF)
open Formalism.UG (IsUnifV qV)
noncomputable section
open GlobalTheory GlobalTheory.SplitLval
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.SplitLval.npow_splitPrime {v : Pl F} (t : E →ₐ[F] Fv F v) (z : ℂ) : GlobalTheory.LFun.npow (splitPrime t) z = (qV F v : ℂ) ^ z := by sorry
