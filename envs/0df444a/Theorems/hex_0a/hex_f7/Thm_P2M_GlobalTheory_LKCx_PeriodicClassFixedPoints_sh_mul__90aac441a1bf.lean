-- Prove2me | Theorems.hex_0a.hex_f7.Thm_P2M_GlobalTheory_LKCx_PeriodicClassFixedPoints_sh_mul__90aac441a1bf
-- name    : P2M_GlobalTheory_LKCx_PeriodicClassFixedPoints_sh_mul__90aac441a1bf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T20:34:22.631227+00:00
-- url     : https://prove2.me/theorems/0af787b4-519f-55e6-ab5b-a653da7e3144
-- title:
--   P2 M Global Theory LKCx Periodic Class Fixed Points sh mul  90aac441a1bf: P2 M Global Theory LKCx Periodic Class Fixed Points sh mul  90aac441a1bf
-- statement:
--   The P2 M Global Theory LKCx Periodic Class Fixed Points sh mul  90aac441a1bf construction uses the P2 M Global Theory LKCx Periodic Class Fixed Points sh mul  90aac441a1bf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteKottwitzClassesPerMinpolyAEqOne.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteKottwitzClassesPerMinpolyAEqOne.lean#L17-L18

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_9d.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitsConjOfMinpolyEqOfSeparable
import Definitions.hex_4d.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugatePairRelated
import Definitions.hex_b3.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SameElementSignAmbiguity
import Definitions.hex_f8.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFixedUnitClassesCentralizerRegularStatement
import Definitions.hex_b9.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KottwitzPairFormRatioLocalScalarNormStatement
import Definitions.hex_7a.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteKottwitzClassesPerMinpolyAEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.LKCx GlobalTheory.LKCx.PeriodicClassFixedPoints
variable {p : ℕ} [Fact p.Prime]

theorem P2M_GlobalTheory_LKCx_PeriodicClassFixedPoints_sh_mul__90aac441a1bf (G : HTGroup p) (a b : G.C) : sh G (a * b) = sh G b * sh G a := by sorry

alias «GlobalTheory».«LKCx».«PeriodicClassFixedPoints».«sh_mul'» := P2M_GlobalTheory_LKCx_PeriodicClassFixedPoints_sh_mul__90aac441a1bf
