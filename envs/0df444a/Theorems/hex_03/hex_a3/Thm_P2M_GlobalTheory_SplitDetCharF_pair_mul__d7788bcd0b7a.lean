-- Prove2me | Theorems.hex_03.hex_a3.Thm_P2M_GlobalTheory_SplitDetCharF_pair_mul__d7788bcd0b7a
-- name    : P2M_GlobalTheory_SplitDetCharF_pair_mul__d7788bcd0b7a
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:55:36.431277+00:00
-- url     : https://prove2.me/theorems/03a3d3d2-111f-5387-8e0a-fcdec2d03566
-- title:
--   P2 M Global Theory Split Det Char F pair mul  d7788bcd0b7a: P2 M Global Theory Split Det Char F pair mul  d7788bcd0b7a
-- statement:
--   The P2 M Global Theory Split Det Char F pair mul  d7788bcd0b7a construction uses the P2 M Global Theory Split Det Char F pair mul  d7788bcd0b7a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHalfAbstract.lean#L56-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHalfAbstract.lean#L56-L57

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

theorem P2M_GlobalTheory_SplitDetCharF_pair_mul__d7788bcd0b7a (α : Af F) (b : AF F) : pairA F 0 α * b = pairA F 0 (α * sndA F b) := by sorry

alias «GlobalTheory».«SplitDetCharF».«pair_mul'» := P2M_GlobalTheory_SplitDetCharF_pair_mul__d7788bcd0b7a
