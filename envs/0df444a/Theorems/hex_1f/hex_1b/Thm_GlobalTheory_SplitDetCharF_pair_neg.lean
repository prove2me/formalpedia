-- Prove2me | Theorems.hex_1f.hex_1b.Thm_GlobalTheory_SplitDetCharF_pair_neg
-- name    : GlobalTheory.SplitDetCharF.pair_neg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:14:04.897486+00:00
-- url     : https://prove2.me/theorems/1f1b0275-1ba9-5c77-a360-788011b58d61
-- title:
--   Split Det Char F: pair neg
-- statement:
--   The Split Det Char F construction uses the pair neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHalfAbstract.lean#L59-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHalfAbstract.lean#L59-L60

import Mathlib
import Definitions.hex_ad.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfPartFPlaceIdem
import Definitions.hex_73.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_QuadraticExtNormFormOverAlgebra
import Definitions.hex_93.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHalfAbstract
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.SplitDetCharF
variable (F : Type) [Field F] [NumberField F]

theorem GlobalTheory.SplitDetCharF.pair_neg (α : Af F) : -pairA F 0 α = pairA F 0 (-α) := by sorry
