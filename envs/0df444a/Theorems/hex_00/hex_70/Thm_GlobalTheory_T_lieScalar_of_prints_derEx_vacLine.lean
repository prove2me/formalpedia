-- Prove2me | Theorems.hex_00.hex_70.Thm_GlobalTheory_T_lieScalar_of_prints_derEx_vacLine
-- name    : GlobalTheory.T.lieScalar_of_prints_derEx_vacLine
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:14:42.913725+00:00
-- url     : https://prove2.me/theorems/0070a66a-5f43-5541-a765-8d10d7e5df23
-- title:
--   T: lie Scalar of prints der Ex vac Line
-- statement:
--   The T construction uses the lie Scalar of prints der Ex vac Line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieScalarStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieScalarStatement.lean#L7-L8

import Mathlib
import Definitions.hex_18.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieScalar
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_a7.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieScalarStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.lieScalar_of_prints_derEx_vacLine : GlobalTheory.FunPr.Hypotheses₂ → GlobalTheory.RealLift.DerEx → GlobalTheory.RealLift.VacLine → GlobalTheory.RealLift.LieScalar := by sorry
