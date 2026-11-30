-- Prove2me | Theorems.hex_1b.hex_83.Thm_GlobalTheory_OrbDesc_NSum_measurable_of_continuous
-- name    : GlobalTheory.OrbDesc.NSum.measurable_of_continuous
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:26:18.376971+00:00
-- url     : https://prove2.me/theorems/1b8318b2-e13b-5240-85cc-15247f135d87
-- title:
--   NSum: measurable of continuous
-- statement:
--   The NSum construction uses the measurable of continuous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinsumUnipotentConjEqZeroOfConstantTermZero.lean#L116-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinsumUnipotentConjEqZeroOfConstantTermZero.lean#L116-L119

import Mathlib
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_ce.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockParOpp
import Definitions.hex_d9.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocPartMul
import Definitions.hex_df.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumUnipotentConjEqZeroOfConstantTermZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.OrbDesc GlobalTheory.OrbDesc.NSum
variable {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [MeasurableSpace K]
  [BorelSpace K] {a b : ℕ}

theorem GlobalTheory.OrbDesc.NSum.measurable_of_continuous {W : Type} [TopologicalSpace W] [MeasurableSpace W] [BorelSpace W]
    (g : W → Fin a → Fin b → K) (hg : Continuous g) : Measurable g := by sorry
