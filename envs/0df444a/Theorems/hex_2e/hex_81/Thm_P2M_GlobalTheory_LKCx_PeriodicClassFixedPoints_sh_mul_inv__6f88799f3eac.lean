-- Prove2me | Theorems.hex_2e.hex_81.Thm_P2M_GlobalTheory_LKCx_PeriodicClassFixedPoints_sh_mul_inv__6f88799f3eac
-- name    : P2M_GlobalTheory_LKCx_PeriodicClassFixedPoints_sh_mul_inv__6f88799f3eac
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T20:37:44.20853+00:00
-- url     : https://prove2.me/theorems/2e81e4b6-88f6-5ea1-a111-b88d3f2e72c6
-- title:
--   P2 M Global Theory LKCx Periodic Class Fixed Points sh mul inv  6f88799f3eac: P2 M Global Theory LKCx Periodic Class Fixed Points sh mul inv  6f88799f3eac
-- statement:
--   The P2 M Global Theory LKCx Periodic Class Fixed Points sh mul inv  6f88799f3eac construction uses the P2 M Global Theory LKCx Periodic Class Fixed Points sh mul inv  6f88799f3eac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteKottwitzClassesPerMinpolyAEqOne.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteKottwitzClassesPerMinpolyAEqOne.lean#L22-L23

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

theorem P2M_GlobalTheory_LKCx_PeriodicClassFixedPoints_sh_mul_inv__6f88799f3eac (G : HTGroup p) (e : G.Cˣ) : sh G (e : G.C) * sh G ((e⁻¹ : G.Cˣ) : G.C) = 1 := by sorry

alias «GlobalTheory».«LKCx».«PeriodicClassFixedPoints».«sh_mul_inv'» := P2M_GlobalTheory_LKCx_PeriodicClassFixedPoints_sh_mul_inv__6f88799f3eac
