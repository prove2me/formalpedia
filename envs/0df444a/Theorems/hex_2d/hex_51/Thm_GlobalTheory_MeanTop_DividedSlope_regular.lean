-- Prove2me | Theorems.hex_2d.hex_51.Thm_GlobalTheory_MeanTop_DividedSlope_regular
-- name    : GlobalTheory.MeanTop.DividedSlope.regular
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:44:59.225545+00:00
-- url     : https://prove2.me/theorems/2d5102f2-ef04-5d66-8788-f8f0e504f1d8
-- title:
--   Divided Slope: regular
-- statement:
--   The Divided Slope construction uses the regular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PosDividedSlopeWeightsBaseHeight.lean#L86-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PosDividedSlopeWeightsBaseHeight.lean#L86-L88

import Mathlib
import Definitions.hex_31.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DividedWeightUnique
import Definitions.hex_e8.hex_c3.Def_Formalism_MeanHeightDescent_CovolumeFullAssemblyWeighted
import Definitions.hex_b2.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedWeightEntriesSignsSizes
import Definitions.hex_3c.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedWeightGapsBlockAndBarStatement
import Definitions.hex_86.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightDivisionL1BoundStatement
import Definitions.hex_1d.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PosDividedSlopeWeightsBaseHeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.L2.Indef.Tree NumberField GlobalTheory.MeanTop
open GlobalTheory GlobalTheory.MeanTop GlobalTheory.MeanTop.DividedSlope
variable {ι : Type} [Fintype ι] {N : ℕ} (W : Wts ι N)

theorem GlobalTheory.MeanTop.DividedSlope.regular (hW : W.Hyp) (hD : W.IsDiv) (τ : ι) (a b : Fin N) (hab : a < b) :
    reWt W.u' τ b < reWt W.u' τ a := by sorry
