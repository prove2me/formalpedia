-- Prove2me | Theorems.hex_1d.hex_3a.Thm_GlobalTheory_RealLift_GenLift_admissible_traceCharacterGKModule
-- name    : GlobalTheory.RealLift.GenLift.admissible_traceCharacterGKModule
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T16:32:33.844966+00:00
-- url     : https://prove2.me/theorems/1d3a1b57-9d3c-5331-ae01-bc75ed5fde5f
-- title:
--   Gen Lift: admissible trace Character GKModule
-- statement:
--   The Gen Lift construction uses the admissible trace Character GKModule property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsJointShapeGenerated.lean#L138-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsJointShapeGenerated.lean#L138-L139

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_d2.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinFirst
import Definitions.hex_48.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockJointHarmonicsHighestWeightEqBotOfNotShape
import Definitions.hex_c2.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankFockJointHarmonicsHighestWeightOfShape
import Definitions.hex_ab.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JointShapeUniqueAndDegWEq
import Definitions.hex_49.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPolynomialsLocallyFiniteRationalWeights
import Definitions.hex_d4.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicsGradedCompactStable
import Definitions.hex_1e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsJointShapeGenerated
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.FockAlg.MinFirst
noncomputable section
open GlobalTheory GlobalTheory.RealLift GlobalTheory.RealLift.GenLift
variable {P Q R S : ℕ}

theorem GlobalTheory.RealLift.GenLift.admissible_traceCharacterGKModule (p q : ℕ) (x : ℚ) : AdmGK (chMod p q x) := by sorry
