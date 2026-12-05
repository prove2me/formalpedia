-- Prove2me | Theorems.hex_1a.hex_3e.Thm_P2M_GlobalTheory_LKCx_PeriodicClassFixedPoints_sh_one__d268bd7d7248
-- name    : P2M_GlobalTheory_LKCx_PeriodicClassFixedPoints_sh_one__d268bd7d7248
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T20:44:24.944599+00:00
-- url     : https://prove2.me/theorems/1a3eb56e-14c1-55e6-ab2c-4eccc5329827
-- title:
--   P2 M Global Theory LKCx Periodic Class Fixed Points sh one  d268bd7d7248: P2 M Global Theory LKCx Periodic Class Fixed Points sh one  d268bd7d7248
-- statement:
--   The P2 M Global Theory LKCx Periodic Class Fixed Points sh one  d268bd7d7248 construction uses the P2 M Global Theory LKCx Periodic Class Fixed Points sh one  d268bd7d7248 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteKottwitzClassesPerMinpolyAEqOne.lean#L20-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteKottwitzClassesPerMinpolyAEqOne.lean#L20-L20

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

theorem P2M_GlobalTheory_LKCx_PeriodicClassFixedPoints_sh_one__d268bd7d7248 (G : HTGroup p) : sh G 1 = 1 := by sorry

alias «GlobalTheory».«LKCx».«PeriodicClassFixedPoints».«sh_one'» := P2M_GlobalTheory_LKCx_PeriodicClassFixedPoints_sh_one__d268bd7d7248
